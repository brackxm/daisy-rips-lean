/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.FiniteFiltration
import DaisyRips.Topology.StarConeTopology
import DaisyRips.Combinatorics.CrossPolytopeBall
import DaisyRips.Combinatorics.CoordinateCubes
import DaisyRips.Combinatorics.MinimalNonfaceCounts
import DaisyRips.Combinatorics.ScaleThreeReplacementCount
import DaisyRips.Homology.RealizationBoundarySphere
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.ZMod.Basic

open Finset SimpleGraph Convexity ContinuousMap
open scoped Classical symmDiff

namespace DaisyRips

/-- The Hamming-distance-three graph on an arbitrary Boolean family. -/
def scaleThreeRipsGraph {α : Type*} [DecidableEq α] (D : Set (Finset α)) : SimpleGraph D where
  Adj A B := A ≠ B ∧ (A.1 ∆ B.1).card ≤ 3
  symm.symm A B h := ⟨h.1.symm, by simpa only [symmDiff_comm] using h.2⟩
  loopless.irrefl A h := h.1 rfl

/-- The scale-three Vietoris–Rips complex of a Boolean family. -/
def scaleThreeRipsComplex {α : Type*} [DecidableEq α] (D : Set (Finset α)) :
    AbstractSimplicialComplex D :=
  cliqueComplex (scaleThreeRipsGraph D)

def scaleThreeVertexInclusion {α : Type*} {D E : Set (Finset α)} (h : E ⊆ D) : E ↪ D :=
  ⟨fun x => ⟨x.val, h x.prop⟩, fun _ _ he => by
    have hval := congrArg (fun z : D => z.val) he
    exact Subtype.ext hval⟩

theorem scaleThreeVertexInclusion_faces {α : Type*} [DecidableEq α]
    {D E : Set (Finset α)} (h : E ⊆ D) :
    ∀ F ∈ scaleThreeRipsComplex E, F.image (scaleThreeVertexInclusion h) ∈ scaleThreeRipsComplex D := by
  intro F hF
  let j := scaleThreeVertexInclusion h
  refine ⟨hF.1.image _, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨hxy, (hF.2 ha hb (fun he => hxy (congrArg j he))).2⟩

/-- The continuous map induced by inclusion of Hamming vertex subsets. -/
noncomputable def scaleThreeRipsInclusionMap {α : Type*} [DecidableEq α] [Fintype α]
    {D E : Set (Finset α)} (h : E ⊆ D) :
    C(geometricRealization (scaleThreeRipsComplex E),
      geometricRealization (scaleThreeRipsComplex D)) :=
  realizationMap (scaleThreeVertexInclusion h) (scaleThreeVertexInclusion_faces h)

/-- If a vertex is within distance three of the whole family, the actual
scale-three realization contracts to it. -/
theorem scaleThreeRips_contractible_of_center {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (v : D) (hnear : ∀ x : D, (v.val ∆ x.val).card ≤ 3) :
    ContractibleSpace (geometricRealization (scaleThreeRipsComplex D)) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨realizationVertex _ v, ⟨realizationConeHomotopy _ v (ContinuousMap.id _) ?_⟩⟩
  intro x
  have hx := x.prop
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  rw [Finset.coe_insert]
  exact hx.2.insert (fun w _ hne => ⟨hne, hnear w⟩)

private def deleteForbiddenFace {α : Type*} [DecidableEq α]
    (P X : Finset α) : Finset α :=
  if P ⊆ X then X \ P else X

private theorem deleteForbiddenFace_subset {α : Type*} [DecidableEq α]
    (P X : Finset α) : deleteForbiddenFace P X ⊆ X := by
  unfold deleteForbiddenFace
  split
  · exact Finset.sdiff_subset
  · exact Finset.Subset.rfl

private theorem deleteForbiddenFace_avoids {α : Type*} [DecidableEq α]
    {P : Finset α} (hP : P.Nonempty) (X : Finset α) : ¬ P ⊆ deleteForbiddenFace P X := by
  by_cases h : P ⊆ X
  · rw [deleteForbiddenFace, ite_eq_left h]
    obtain ⟨p, hp⟩ := hP
    exact fun hs => (mem_sdiff.mp (hs hp)).2 hp
  · simp [deleteForbiddenFace, h]

private theorem deleteForbiddenFace_nonexpanding {α : Type*} [DecidableEq α]
    {P : Finset α} (hP : P.card ≤ 2) (X Y : Finset α) :
    (deleteForbiddenFace P X ∆ deleteForbiddenFace P Y).card ≤ (X ∆ Y).card := by
  have hsdiff (A B : Finset α) : (A ∆ B) \ P = (A \ P) ∆ (B \ P) := by
    ext a
    simp only [mem_sdiff, mem_symmDiff]
    tauto
  have hinter (A B : Finset α) : (A ∆ B) ∩ P = (A ∩ P) ∆ (B ∩ P) := by
    ext a
    simp only [mem_inter, mem_symmDiff]
    tauto
  have hout (A : Finset α) : deleteForbiddenFace P A \ P = A \ P := by
    unfold deleteForbiddenFace
    split
    · ext a
      simp
    · rfl
  have hin (A : Finset α) :
      deleteForbiddenFace P A ∩ P = if P ⊆ A then ∅ else A ∩ P := by
    unfold deleteForbiddenFace
    split
    · ext a
      simp
    · rfl
  have hone (A : Finset α) (hA : ¬ P ⊆ A) :
      (A ∩ P).card ≤ (P ∆ (A ∩ P)).card := by
    have hlt : (A ∩ P).card < P.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
      intro he
      exact hA (he ▸ Finset.inter_subset_left)
    rw [symmDiff_of_ge Finset.inter_subset_right]
    have hsum := Finset.card_sdiff_add_card_eq_card
      (show A ∩ P ⊆ P from Finset.inter_subset_right)
    omega
  have hzero (A : Finset α) : (∅ : Finset α) ∆ A = A := by
    ext a
    simp [mem_symmDiff]
  have hzero' (A : Finset α) : A ∆ (∅ : Finset α) = A := by rw [symmDiff_comm, hzero]
  rw [← Finset.card_sdiff_add_card_inter (deleteForbiddenFace P X ∆ deleteForbiddenFace P Y) P,
    ← Finset.card_sdiff_add_card_inter (X ∆ Y) P, hsdiff, hout, hout, ← hsdiff,
    Nat.add_le_add_iff_left, hinter, hin, hin, hinter]
  by_cases hX : P ⊆ X <;> by_cases hY : P ⊆ Y
  · simp [hX, hY]
  · rw [Finset.inter_eq_right.mpr hX]
    simpa [hX, hY, hzero] using hone Y hY
  · rw [Finset.inter_eq_right.mpr hY, symmDiff_comm (X ∩ P) P]
    simpa [hX, hY, hzero'] using hone X hX
  · simp [hX, hY]

private theorem exists_forbiddenFaces_retraction {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (hF : ∀ P ∈ F, P.Nonempty ∧ P.card ≤ 2) :
    ∃ r : Finset α → Finset α,
      (∀ X Y, (r X ∆ r Y).card ≤ (X ∆ Y).card) ∧
      (∀ X, ∀ P ∈ F, ¬ P ⊆ r X) ∧
      (∀ X, (∀ P ∈ F, ¬ P ⊆ X) → r X = X) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨id, by simp⟩
  | insert P F _ ih =>
    obtain ⟨r, hr, havoid, hfix⟩ := ih (fun Q hQ => hF Q (mem_insert_of_mem hQ))
    have hP := hF P (mem_insert_self _ _)
    refine ⟨deleteForbiddenFace P ∘ r, fun X Y =>
      (deleteForbiddenFace_nonexpanding hP.2 _ _).trans (hr X Y), ?_, ?_⟩
    · intro X Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · exact deleteForbiddenFace_avoids hP.1 _
      · exact fun h => havoid X Q hQ (h.trans (deleteForbiddenFace_subset _ _))
    · intro X hX
      have he := hfix X (fun Q hQ => hX Q (mem_insert_of_mem hQ))
      simp [Function.comp_apply, he, deleteForbiddenFace, hX P (mem_insert_self _ _)]

/-- Every nonempty flag downset of a finite cube is a Hamming-nonexpanding retract. -/
theorem flagDownset_hamming_retract {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2) :
    ∃ r : Finset α → D,
      (∀ X Y, ((r X).val ∆ (r Y).val).card ≤ (X ∆ Y).card) ∧
      ∀ X : D, r X.val = X := by
  classical
  let F := (Finset.univ : Finset (Finset α)).filter (IsMinimalNonface D)
  have hempty : (∅ : Finset α) ∈ D := by
    obtain ⟨X, hX⟩ := hne
    exact hD hX (Finset.empty_subset X)
  have hF (P : Finset α) (hP : P ∈ F) : P.Nonempty ∧ P.card ≤ 2 := by
    have hmin := (Finset.mem_filter.mp hP).2
    exact ⟨Finset.nonempty_iff_ne_empty.mpr (fun he => hmin.1 (he ▸ hempty)), hflag P hmin⟩
  obtain ⟨r, hr, havoid, hfix⟩ := exists_forbiddenFaces_retraction F hF
  have hmem (X : Finset α) : r X ∈ D := by
    by_contra hn
    obtain ⟨P, hP, hmin⟩ := exists_minimalNonface_subset D (r X) hn
    exact havoid X P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin⟩) hP
  refine ⟨fun X => ⟨r X, hmem X⟩, hr, fun X => Subtype.ext (hfix X.val ?_)⟩
  intro P hP hPX
  exact (Finset.mem_filter.mp hP).2.1 (hD X.prop hPX)

/-- Inclusion of a flag downset into the full cube has a continuous left
inverse at scale three. -/
theorem scaleThreeRips_flag_inclusion_retract {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2) :
    ∃ r : C(geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))),
          geometricRealization (scaleThreeRipsComplex D)),
      Function.LeftInverse r (scaleThreeRipsInclusionMap (Set.subset_univ D)) := by
  obtain ⟨r, hr, hfix⟩ := flagDownset_hamming_retract hD hne hflag
  let j := scaleThreeVertexInclusion (Set.subset_univ D)
  let p (X : (Set.univ : Set (Finset α))) : D := r X.val
  have hp : ∀ s : Finset (Set.univ : Set (Finset α)),
      s ∈ scaleThreeRipsComplex Set.univ → s.image p ∈ scaleThreeRipsComplex D := by
    intro s hs
    refine ⟨hs.1.image _, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨hxy, (hr a.val b.val).trans (hs.2 ha hb (fun he => hxy (congrArg p he))).2⟩
  refine ⟨realizationMap p hp, ?_⟩
  intro x
  apply Subtype.ext
  have hcomp : p ∘ j = id := funext hfix
  change (x.1.map j).map p = x.1
  rw [← StdSimplex.map_comp, hcomp, StdSimplex.map_id]

/-- The Hamming retraction of a flag downset induces a retraction of the
actual scale-three Rips realizations. -/
theorem scaleThreeRips_flag_retract {α : Type*} [DecidableEq α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty)
    (hflag : MinimalNonfaceSizeBound D 2) :
    ∃ (j : C(geometricRealization (scaleThreeRipsComplex D),
          geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α)))))
      (r : C(geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset α))),
          geometricRealization (scaleThreeRipsComplex D))),
      Function.LeftInverse r j := by
  obtain ⟨r, hr⟩ := scaleThreeRips_flag_inclusion_retract hD hne hflag
  exact ⟨scaleThreeRipsInclusionMap (Set.subset_univ D), r, hr⟩

/-- The diagonal and ordered cross-distance conditions for a skew Hamming system. -/
def HammingSkewPairs {α : Type*} [DecidableEq α] (r : ℕ) {k : ℕ}
    (v w : Fin k → Finset α) : Prop :=
  (∀ i, r < (v i ∆ w i).card) ∧ (∀ i j, i < j → (v i ∆ w j).card ≤ r)

/-- Doubling a close-skew system gives an ordinary skew system. The numerical
ordinary skew bound is the input from Gao and Zhao's theorem. -/
theorem closeSkewPairs_le_of_skew_bound {α : Type*} [DecidableEq α] {r k : ℕ}
    (hbound : ∀ {m : ℕ} (a b : Fin m → Finset α), HammingSkewPairs r a b → m ≤ 2 ^ (r + 1))
    (v w : Fin k → Finset α) (hskew : HammingSkewPairs r v w)
    (hclose : ∀ i j, (v i ∆ v j).card ≤ r) : k ≤ 2 ^ r := by
  let a := Fin.append v (w ∘ Fin.rev)
  let b := Fin.append w (v ∘ Fin.rev)
  have hab : HammingSkewPairs r a b := by
    constructor
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [a, b, Fin.append_left] using hskew.1 j
      · simpa only [a, b, Fin.append_right, Function.comp_apply,
          symmDiff_comm (w j.rev) (v j.rev)] using hskew.1 j.rev
    · intro i j
      refine Fin.addCases (fun s => ?_) (fun s => ?_) i <;>
        refine Fin.addCases (fun t => ?_) (fun t => ?_) j
      · intro h
        have hst : s < t := h
        simpa only [a, b, Fin.append_left] using hskew.2 s t hst
      · intro _
        simpa only [a, b, Fin.append_left, Fin.append_right, Function.comp_apply] using hclose s t.rev
      · intro h
        change k + s.val < t.val at h
        omega
      · intro h
        change k + s.val < k + t.val at h
        have hst : s < t := by omega
        simpa only [a, b, Fin.append_right, Function.comp_apply,
          symmDiff_comm (w s.rev) (v t.rev)] using hskew.2 t.rev s.rev (Fin.rev_lt_rev.mpr hst)
  have h := hbound a b hab
  rw [pow_succ] at h
  omega

/-- Prepending a center and a far witness reduces the close-skew bound by one
inside a ball. The far witness can be outside the vertex subset of the link. -/
theorem closeSkewPairs_ball_le_of_skew_bound {α : Type*} [DecidableEq α] {r k : ℕ}
    (hbound : ∀ {m : ℕ} (a b : Fin m → Finset α), HammingSkewPairs r a b → m ≤ 2 ^ (r + 1))
    (v w : Fin k → Finset α) (hskew : HammingSkewPairs r v w)
    (hclose : ∀ i j, (v i ∆ v j).card ≤ r)
    {y z : Finset α} (hyz : r < (y ∆ z).card)
    (hv : ∀ i, (y ∆ v i).card ≤ r) (hw : ∀ i, (y ∆ w i).card ≤ r) :
    k ≤ 2 ^ r - 1 := by
  let a : Fin (k + 1) → Finset α := Fin.cons y v
  let b : Fin (k + 1) → Finset α := Fin.cons z w
  have hab : HammingSkewPairs r a b := by
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [a, b, Fin.cons_zero] using hyz
      · simpa only [a, b, Fin.cons_succ] using hskew.1 j
    · intro i j
      refine Fin.cases ?_ (fun s => ?_) i <;> refine Fin.cases ?_ (fun t => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · intro _
        simpa only [a, b, Fin.cons_zero, Fin.cons_succ] using hw t
      · exact fun h => (not_lt_of_ge (Fin.zero_le _)) h |>.elim
      · intro h
        simpa only [a, b, Fin.cons_succ] using hskew.2 s t (Fin.succ_lt_succ_iff.mp h)
  have hnear (i j : Fin (k + 1)) : (a i ∆ a j).card ≤ r := by
    refine Fin.cases ?_ (fun s => ?_) i <;> refine Fin.cases ?_ (fun t => ?_) j
    · simp [a]
    · simpa only [a, Fin.cons_zero, Fin.cons_succ] using hv t
    · simpa only [a, Fin.cons_zero, Fin.cons_succ, symmDiff_comm (v s) y] using hv s
    · simpa only [a, Fin.cons_succ] using hclose s t
  have h := closeSkewPairs_le_of_skew_bound hbound a b hab hnear
  omega

noncomputable section

open AddMonoidAlgebra

private abbrev HammingSlot (d : ℕ) := Fin d → ZMod 2

private def hammingSlotUnit {d : ℕ} (i : Fin d) : HammingSlot d := Pi.single i 1

private def hammingSlotWeight {d : ℕ} (s : HammingSlot d) : ℕ :=
  (Finset.univ.filter fun i => s i ≠ 0).card

private theorem slotWeight_zero {d : ℕ} : hammingSlotWeight (0 : HammingSlot d) = 0 := by
  simp [hammingSlotWeight]

private theorem slotWeight_top (d : ℕ) : hammingSlotWeight (fun _ : Fin d => 1) = d := by
  simp [hammingSlotWeight]

private theorem slotWeight_unit {d : ℕ} (i : Fin d) : hammingSlotWeight (hammingSlotUnit i) = 1 := by
  have he : (Finset.univ.filter fun j => hammingSlotUnit i j ≠ 0) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hammingSlotUnit]
    · simp [hammingSlotUnit, h]
  rw [hammingSlotWeight, he, Finset.card_singleton]

private theorem slotWeight_add_le {d : ℕ} (g h : HammingSlot d) :
    hammingSlotWeight (g + h) ≤ hammingSlotWeight g + hammingSlotWeight h := by
  apply le_trans (Finset.card_le_card _) (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hx ⊢
  by_contra! h
  exact hx (by simp [h.1, h.2])

private theorem slotUnit_add_self {d : ℕ} (i : Fin d) : hammingSlotUnit i + hammingSlotUnit i = 0 := by
  ext j
  by_cases h : j = i
  · subst j
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simpa only [Pi.add_apply, hammingSlotUnit, Pi.single_eq_same, Pi.zero_apply] using h2
  · simp [hammingSlotUnit, Pi.single_eq_of_ne h]

private theorem slotUnit_sum (d : ℕ) : ∑ i : Fin d, hammingSlotUnit i = fun _ => 1 := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [hammingSlotUnit]
  · intro i _ h
    exact Pi.single_eq_of_ne h.symm _
  · simp

private def hammingSlotFactor {α R : Type*} [CommRing R] {d : ℕ}
    (z : α → Fin d → R) (a : α) : AddMonoidAlgebra R (HammingSlot d) :=
  1 + ∑ i : Fin d, (AddMonoidAlgebra.single 0 (z a i) + AddMonoidAlgebra.single (hammingSlotUnit i) (z a i))

private def hammingSlotProduct {α R : Type*} [CommRing R] {d : ℕ}
    (z : α → Fin d → R) (A : Finset α) : AddMonoidAlgebra R (HammingSlot d) :=
  ∏ a ∈ A, hammingSlotFactor z a

private theorem hammingSlotFactor_sq {α R : Type*} [CommRing R] [CharP R 2] {d : ℕ}
    (z : α → Fin d → R) (a : α) : hammingSlotFactor z a ^ 2 = 1 := by
  let : CharP (AddMonoidAlgebra R (HammingSlot d)) 2 :=
    charP_of_injective_ringHom
      (f := (AddMonoidAlgebra.singleZeroRingHom : R →+* AddMonoidAlgebra R (HammingSlot d)))
      (fun r s h => by simpa using congrArg (fun x : AddMonoidAlgebra R (HammingSlot d) => x.coeff 0) h)
      2
  rw [hammingSlotFactor, CharTwo.add_sq, CharTwo.sum_sq, one_pow]
  have hz : (∑ i : Fin d,
      (AddMonoidAlgebra.single (0 : HammingSlot d) (z a i)
        + AddMonoidAlgebra.single (hammingSlotUnit i) (z a i)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    rw [CharTwo.add_sq, pow_two, pow_two, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, zero_add, slotUnit_add_self, ← AddMonoidAlgebra.single_add,
      ← two_mul, h2, zero_mul, AddMonoidAlgebra.single_zero]
  rw [hz, add_zero]

private theorem hammingSlotFactor_supported {α R : Type*} [CommRing R] {d : ℕ}
    (z : α → Fin d → R) (a : α) (s : HammingSlot d) (hs : 1 < hammingSlotWeight s) :
    (hammingSlotFactor z a).coeff s = 0 := by
  rw [hammingSlotFactor, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hn : (0 : HammingSlot d) ≠ s := fun h => by rw [← h, slotWeight_zero] at hs; omega
  rw [ite_eq_right hn, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ite_eq_right hn, zero_add]
  exact ite_eq_right (fun h => by rw [← h, slotWeight_unit] at hs; omega)

private theorem hammingSlotProduct_supported {α R : Type*} [CommRing R] [DecidableEq α] {d : ℕ}
    (z : α → Fin d → R) (A : Finset α) (s : HammingSlot d) (hs : A.card < hammingSlotWeight s) :
    (hammingSlotProduct z A).coeff s = 0 := by
  classical
  induction A using Finset.induction_on generalizing s with
  | empty =>
    rw [hammingSlotProduct, Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    apply ite_eq_right
    intro he
    rw [← he, slotWeight_zero] at hs
    omega
  | @insert a A ha ih =>
    rw [hammingSlotProduct, Finset.prod_insert ha]
    change (hammingSlotFactor z a * hammingSlotProduct z A).coeff s = _
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro g _
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro h _
    split
    · rename_i he
      have hw := slotWeight_add_le g h
      rw [he] at hw
      rw [Finset.card_insert_of_notMem ha] at hs
      by_cases hg : 1 < hammingSlotWeight g
      · rw [hammingSlotFactor_supported z a g hg, zero_mul]
      · rw [ih h (by omega), mul_zero]
    · rfl

private theorem hammingSlotProduct_symmDiff {α R : Type*} [DecidableEq α] [CommRing R] [CharP R 2] {d : ℕ}
    (z : α → Fin d → R) (a b : Finset α) :
    hammingSlotProduct z a * hammingSlotProduct z b = hammingSlotProduct z (a ∆ b) := by
  classical
  unfold hammingSlotProduct
  have splitProd (a b : Finset α) : (∏ x ∈ a, hammingSlotFactor z x) =
      (∏ x ∈ a \ b, hammingSlotFactor z x) * (∏ x ∈ a ∩ b, hammingSlotFactor z x) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr
      fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2), Finset.sdiff_union_inter]
  calc
    _ = ((∏ x ∈ a \ b, hammingSlotFactor z x) * (∏ x ∈ a ∩ b, hammingSlotFactor z x)) *
        ((∏ x ∈ b \ a, hammingSlotFactor z x) * (∏ x ∈ b ∩ a, hammingSlotFactor z x)) :=
      congrArg₂ (· * ·) (splitProd a b) (splitProd b a)
    _ = _ := by
        have h : (∏ x ∈ a ∩ b, hammingSlotFactor z x) * (∏ x ∈ b ∩ a, hammingSlotFactor z x) = 1 := by
          rw [Finset.inter_comm b a, ← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro x _
          rw [← pow_two, hammingSlotFactor_sq]
        rw [symmDiff_def, Finset.prod_union]
        · calc
            _ = ((∏ x ∈ a \ b, hammingSlotFactor z x) * (∏ x ∈ b \ a, hammingSlotFactor z x)) *
                ((∏ x ∈ a ∩ b, hammingSlotFactor z x) * (∏ x ∈ b ∩ a, hammingSlotFactor z x)) := by ac_rfl
            _ = _ := by rw [h, mul_one]
        · exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

private theorem hammingSlotProduct_map {α R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (z : α → Fin d → R) (A : Finset α) :
    AddMonoidAlgebra.mapRingHom (HammingSlot d) f (hammingSlotProduct z A) =
      hammingSlotProduct (fun a i => f (z a i)) A := by
  simp [hammingSlotProduct, hammingSlotFactor, map_prod, map_add, map_sum]

private theorem hammingSlotProduct_top_ne_zero {α : Type*} [DecidableEq α] {d : ℕ}
    (A : Finset α) (hA : d ≤ A.card) :
    (hammingSlotProduct (R := MvPolynomial (α × Fin d) (ZMod 2))
      (fun a i => MvPolynomial.X (a, i)) A).coeff (fun _ => 1) ≠ 0 := by
  classical
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hA
  let e : Fin d ↪ α := (B.equivFinOfCardEq hB).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have he (i : Fin d) : e i ∈ A := hBA ((B.equivFinOfCardEq hB).symm i).prop
  let z (a : α) (i : Fin d) : ZMod 2 := if e i = a then 1 else 0
  let φ : MvPolynomial (α × Fin d) (ZMod 2) →+* ZMod 2 :=
    MvPolynomial.eval₂Hom (RingHom.id _) (fun p => z p.1 p.2)
  have heval :
      AddMonoidAlgebra.mapRingHom (HammingSlot d) φ
        (hammingSlotProduct (fun a i => MvPolynomial.X (a, i)) A) = hammingSlotProduct z A := by
    rw [hammingSlotProduct_map]
    congr 1
    funext a i
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hout (a : α) (ha : a ∉ Set.range e) : hammingSlotFactor z a = 1 := by
    have hn (i : Fin d) : e i ≠ a := fun h => ha ⟨i, h⟩
    simp [hammingSlotFactor, z, hn]
  have hin (i : Fin d) : hammingSlotFactor z (e i) = AddMonoidAlgebra.single (hammingSlotUnit i) 1 := by
    unfold hammingSlotFactor
    rw [Finset.sum_eq_single i]
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [z, ite_eq_left rfl]
      rw [← add_assoc, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add, h2,
        AddMonoidAlgebra.single_zero, zero_add]
    · intro j _ hj
      simp [z, hj]
    · simp
  have hsum (S : Finset (Fin d)) :
      (∏ i ∈ S, (AddMonoidAlgebra.single (hammingSlotUnit i) 1 : AddMonoidAlgebra (ZMod 2) (HammingSlot d))) =
        AddMonoidAlgebra.single (∑ i ∈ S, hammingSlotUnit i) 1 := by
    induction S using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddMonoidAlgebra.single_mul_single, mul_one]
  have hp : hammingSlotProduct z A = AddMonoidAlgebra.single (fun _ => 1) 1 := by
    let E := (Finset.univ : Finset (Fin d)).map e
    have hEA : E ⊆ A := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact he i
    unfold hammingSlotProduct
    rw [← Finset.prod_subset hEA (fun a _ h => hout a (by
      rintro ⟨i, rfl⟩
      exact h (Finset.mem_map_of_mem e (Finset.mem_univ i))))]
    change (∏ a ∈ (Finset.univ : Finset (Fin d)).map e, hammingSlotFactor z a) = _
    rw [Finset.prod_map]
    have heq := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl (fun i _ => hin i)
    rw [heq]
    rw [hsum, slotUnit_sum]
  intro hz
  have hevalCoeff := congrArg (fun x : AddMonoidAlgebra (ZMod 2) (HammingSlot d) => x.coeff (fun _ => 1)) heval
  rw [AddMonoidAlgebra.coeff_mapRingHom, hz, map_zero, hp,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hevalCoeff
  exact zero_ne_one hevalCoeff

/-- The binary skew Hamming set-pair bound of Gao and Zhao. The kernel uses
the group algebra of the binary slot vectors, where adding the identity
to a coordinate generator gives a square-zero element. -/
theorem hammingSkewPairs_le {α : Type*} [DecidableEq α] {r k : ℕ}
    (v w : Fin k → Finset α) (hskew : HammingSkewPairs r v w) : k ≤ 2 ^ (r + 1) := by
  classical
  let d := r + 1
  let R := MvPolynomial (α × Fin d) (ZMod 2)
  let F := FractionRing R
  let V := AddMonoidAlgebra F (HammingSlot d)
  let Q (A : Finset α) : AddMonoidAlgebra R (HammingSlot d) :=
    hammingSlotProduct (fun a i => MvPolynomial.X (a, i)) A
  let A (S : Finset α) : V := AddMonoidAlgebra.mapRingHom (HammingSlot d) (algebraMap R F) (Q S)
  let ξ : HammingSlot d := fun _ => 1
  have hCoeff (S T : Finset α) :
      (A S * A T).coeff ξ = algebraMap R F ((Q (S ∆ T)).coeff ξ) := by
    unfold A Q
    rw [← map_mul, hammingSlotProduct_symmDiff, AddMonoidAlgebra.coeff_mapRingHom]
  let L (j : Fin k) : V →ₗ[F] F :=
    ((Finsupp.lapply ξ).comp (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap).comp
      (Algebra.lmul F V (A (w j)))
  have hL (i j : Fin k) : L j (A (v i)) = algebraMap R F ((Q (v i ∆ w j)).coeff ξ) := by
    change (A (w j) * A (v i)).coeff ξ = _
    rw [mul_comm, hCoeff]
  have hBelow (i j : Fin k) (hij : i < j) : L j (A (v i)) = 0 := by
    rw [hL]
    have h := hskew.2 i j hij
    have hweight : (v i ∆ w j).card < hammingSlotWeight ξ := by
      rw [show hammingSlotWeight ξ = d from slotWeight_top d]
      exact Nat.lt_succ_of_le h
    change algebraMap R F ((hammingSlotProduct (fun a i => MvPolynomial.X (a, i))
      (v i ∆ w j)).coeff ξ) = _
    rw [hammingSlotProduct_supported _ _ _ hweight, map_zero]
  have hDiag (j : Fin k) : L j (A (v j)) ≠ 0 := by
    rw [hL]
    have hj : d ≤ (v j ∆ w j).card := hskew.1 j
    intro hz
    exact hammingSlotProduct_top_ne_zero _ hj ((IsFractionRing.injective R F) (hz.trans (map_zero _).symm))
  let a := fun i : Fin k => A (v i)
  have hind : LinearIndependent F a := by
    rw [linearIndependent_iff]
    intro l hl
    by_contra hn
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image l.support id
      (Finsupp.support_nonempty_iff.mpr hn)
    have h := congrArg (L j) hl
    rw [map_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h
    rw [Finset.sum_eq_single j] at h
    · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hj) (hDiag j)) (by simpa only [map_smul, smul_eq_mul] using h)
    · intro i hi hij
      rw [map_smul, hBelow i j ((hmax i hi).lt_of_ne hij), smul_zero]
    · exact fun hn => (hn hj).elim
  let eq : V ≃ₗ[F] (HammingSlot d → F) :=
    (AddMonoidAlgebra.coeffLinearEquiv F).trans (Finsupp.linearEquivFunOnFinite F F (HammingSlot d))
  let : Module.Finite F V := Module.Finite.equiv eq.symm
  have hrank : Module.finrank F V = 2 ^ d := by
    rw [eq.finrank_eq, Module.finrank_pi, Fintype.card_pi]
    simp [ZMod.card]
  have hb := hind.fintype_card_le_finrank
  simpa only [Fintype.card_fin, hrank] using hb

end

/-- The vertex of a coordinate four-cube with fixed ones `B` and varying
coordinates `e`, selected by the bits `p`. -/
def coordinateFourCubeVertex {α : Type*} [DecidableEq α] (B : Finset α)
    (e : Fin 4 ↪ α) (p : Finset (Fin 4)) : Finset α :=
  B ∪ p.map e

private theorem mem_map_coordinate {α : Type*} [DecidableEq α] (e : Fin 4 ↪ α)
    (p : Finset (Fin 4)) (i : Fin 4) : e i ∈ p.map e ↔ i ∈ p := by simp

private theorem not_mem_fixed {α : Type*} [DecidableEq α] {B : Finset α}
    {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e)) (i : Fin 4) : e i ∉ B :=
  fun h => Finset.disjoint_left.mp hb h (Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩)

theorem coordinateFourCubeVertex_injective {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e)) :
    Function.Injective (coordinateFourCubeVertex B e) := by
  intro p q hpq
  ext i
  have h := Finset.ext_iff.mp hpq (e i)
  simpa [coordinateFourCubeVertex, not_mem_fixed hb i] using h

def coordinateFourCubeProjection {α : Type*} [DecidableEq α]
    (e : Fin 4 ↪ α) (x : Finset α) : Finset (Fin 4) :=
  univ.filter (fun i => e i ∈ x)

private theorem coordinateFourCube_dist_split {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e))
    (x : Finset α) (p : Finset (Fin 4)) :
    (x ∆ coordinateFourCubeVertex B e p).card =
      ((x \ univ.map e) ∆ B).card + (coordinateFourCubeProjection e x ∆ p).card := by
  have hset : x ∆ coordinateFourCubeVertex B e p =
      ((x \ univ.map e) ∆ B) ∪ (coordinateFourCubeProjection e x ∆ p).map e := by
    ext a
    by_cases ha : a ∈ (univ : Finset (Fin 4)).map e
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      simp [coordinateFourCubeVertex, coordinateFourCubeProjection, Finset.mem_symmDiff,
        not_mem_fixed hb i]
    · have hnot (q : Finset (Fin 4)) : a ∉ q.map e := fun hm =>
        ha ((Finset.map_subset_map.mpr (subset_univ q)) hm)
      simp [coordinateFourCubeVertex, Finset.mem_symmDiff, ha, hnot]
  rw [hset, Finset.card_union_of_disjoint, Finset.card_map]
  exact Finset.disjoint_left.mpr fun a ha has => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp has
    simp [Finset.mem_symmDiff, not_mem_fixed hb i] at ha

theorem coordinateFourCubeVertex_symmDiff_card {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e))
    (p q : Finset (Fin 4)) :
    (coordinateFourCubeVertex B e p ∆ coordinateFourCubeVertex B e q).card =
      (p ∆ q).card := by
  have hp : coordinateFourCubeProjection e (coordinateFourCubeVertex B e p) = p := by
    ext i
    simp [coordinateFourCubeProjection, coordinateFourCubeVertex, not_mem_fixed hb i]
  have hf : coordinateFourCubeVertex B e p \ univ.map e = B := by
    ext a
    have hl : a ∈ B → a ∉ (univ : Finset (Fin 4)).map e :=
      fun hi => Finset.disjoint_left.mp hb hi
    have hmap : a ∈ p.map e → a ∈ (univ : Finset (Fin 4)).map e :=
      fun hi => Finset.map_subset_map.mpr (subset_univ p) hi
    simp only [coordinateFourCubeVertex, mem_sdiff, mem_union]
    tauto
  simp [coordinateFourCube_dist_split hb, hp, hf]

/-- The chosen facet is even on the first three bits and free on the fourth. -/
def fourCubeMarker : Finset (Finset (Fin 4)) :=
  univ.filter fun p => Even (p.filter (· ≠ 3)).card

/-- Complementation flips parity on the three tested coordinates. -/
private theorem fourCubeMarker_opp (p : Finset (Fin 4)) :
    ((univ \ p) ∈ fourCubeMarker) ↔ p ∉ fourCubeMarker := by
  let bits := (univ : Finset (Fin 4)).erase 3
  have hp : bits.filter (· ∈ p) = p.filter (· ≠ 3) := by
    ext i
    simp [bits, and_comm]
  have hcomp : bits.filter (· ∉ p) = (univ \ p).filter (· ≠ 3) := by
    ext i
    simp [bits, and_comm]
  have hcard := Finset.card_filter_add_card_filter_not (s := bits) (· ∈ p)
  rw [hp, hcomp] at hcard
  have hbits : bits.card = 3 := by simp [bits]
  simp only [fourCubeMarker, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff]
  omega

private theorem fourCube_symmDiff_card_le_three :
    ∀ p q : Finset (Fin 4), (p ∆ q).card ≤ 3 ↔ q ≠ univ \ p := by
  intro p q
  rw [← Nat.lt_succ_iff]
  change (p ∆ q).card < Fintype.card (Fin 4) ↔ _
  rw [Finset.card_lt_iff_ne_univ, ← Finset.compl_eq_univ_sdiff]
  change p ∆ q ≠ (⊤ : Finset (Fin 4)) ↔ q ≠ pᶜ
  rw [ne_eq, symmDiff_eq_top]
  exact not_congr ⟨fun h => h.compl_eq.symm, by rintro rfl; exact isCompl_compl⟩

/-- Each complementary pair has exactly one marker vertex. -/
noncomputable def fourCubeOppositePairEquiv : (fourCubeMarker × Bool) ≃ Finset (Fin 4) where
  toFun p := if p.2 then p.1.1 else univ \ p.1.1
  invFun p := if h : p ∈ fourCubeMarker then (⟨p, h⟩, true)
    else (⟨univ \ p, (fourCubeMarker_opp p).2 h⟩, false)
  left_inv := by
    rintro ⟨⟨p, hp⟩, b⟩
    cases b
    · have hnot : univ \ p ∉ fourCubeMarker := fun h => (fourCubeMarker_opp p).1 h hp
      simp [hnot]
    · simp [hp]
  right_inv := by
    intro p
    by_cases hp : p ∈ fourCubeMarker <;> simp [hp]

@[simp]
theorem fourCubeMarker_card : fourCubeMarker.card = 8 := by
  have h := Fintype.card_congr fourCubeOppositePairEquiv
  norm_num [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_finset] at h
  omega

private theorem fourCubeMarker_diameter :
    ∀ p : Finset (Fin 4), p ∈ fourCubeMarker →
      ∀ q : Finset (Fin 4), q ∈ fourCubeMarker → (p ∆ q).card ≤ 3 := by
  intro p hp q hq
  apply (fourCube_symmDiff_card_le_three p q).mpr
  rintro rfl
  exact (fourCubeMarker_opp p).mp hq hp

/-- Toggling any of the first three bits changes the marker parity. -/
private theorem fourCubeMarker_toggle (p : Finset (Fin 4)) {i : Fin 4} (hi : i ≠ 3) :
    p ∆ {i} ∈ fourCubeMarker ↔ p ∉ fourCubeMarker := by
  let tested := p.filter (· ≠ 3)
  have hfilter : (p ∆ {i}).filter (· ≠ 3) = tested ∆ {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [tested, hi, Finset.mem_symmDiff]
    · simp [tested, hj, Finset.mem_symmDiff]
  have hcard := card_symmDiff_add_two_mul_card_inter tested ({i} : Finset (Fin 4))
  rw [Finset.card_singleton] at hcard
  simp only [fourCubeMarker, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff]
  rw [hfilter]
  change (tested ∆ {i}).card % 2 = 0 ↔ ¬ tested.card % 2 = 0
  omega

private theorem fourCubeMarker_far :
    ∀ p : Finset (Fin 4), ∃ q : Finset (Fin 4), q ∈ fourCubeMarker ∧
      (if p ∈ fourCubeMarker then 3 else 4) ≤ (p ∆ q).card := by
  intro p
  have hfull : p ∆ (univ \ p) = (univ : Finset (Fin 4)) := by
    rw [← Finset.compl_eq_univ_sdiff, symmDiff_compl_self, Finset.top_eq_univ]
  by_cases hp : p ∈ fourCubeMarker
  · refine ⟨(univ \ p) ∆ {0}, (fourCubeMarker_toggle _ (by omega)).mpr ?_, ?_⟩
    · exact fun h => (fourCubeMarker_opp p).mp h hp
    · rw [ite_eq_left hp, ← symmDiff_assoc, hfull, ← Finset.top_eq_univ,
        top_symmDiff, hnot_eq_compl, Finset.card_compl]
      simp
  · exact ⟨univ \ p, (fourCubeMarker_opp p).mpr hp, by simp [hp, hfull]⟩

private theorem fourCubeMarker_mem_empty : (∅ : Finset (Fin 4)) ∈ fourCubeMarker := by
  simp [fourCubeMarker]

private theorem fourCubeMarker_mem_univ : (univ : Finset (Fin 4)) ∉ fourCubeMarker := by
  intro h
  exact (fourCubeMarker_opp ∅).mp (by simpa only [sdiff_empty] using h) fourCubeMarker_mem_empty

/-- The Adams–Virk facet in the ambient cube. Its affine cubical hull is the
entire coordinate four-cube. -/
def coordinateFourCubeMarker {α : Type*} [DecidableEq α] (B : Finset α)
    (e : Fin 4 ↪ α) : Finset (Finset α) :=
  fourCubeMarker.image (coordinateFourCubeVertex B e)

theorem coordinateFourCubeMarker_card {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e)) :
    (coordinateFourCubeMarker B e).card = 8 := by
  rw [coordinateFourCubeMarker,
    Finset.card_image_of_injective _ (coordinateFourCubeVertex_injective hb), fourCubeMarker_card]

theorem coordinateFourCubeMarker_diameter {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e))
    {x y : Finset α} (hx : x ∈ coordinateFourCubeMarker B e)
    (hy : y ∈ coordinateFourCubeMarker B e) : (x ∆ y).card ≤ 3 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  rw [coordinateFourCubeVertex_symmDiff_card hb]
  exact fourCubeMarker_diameter p hp q hq

private theorem coordinateFourCube_template_far {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e))
    (M : Finset (Finset (Fin 4)))
    (hFar : ∀ p : Finset (Fin 4), ∃ q ∈ M, (if p ∈ M then 3 else 4) ≤ (p ∆ q).card)
    {x : Finset α} (hx : x ∉ M.image (coordinateFourCubeVertex B e)) :
    ∃ y ∈ M.image (coordinateFourCubeVertex B e), 3 < (x ∆ y).card := by
  let p := coordinateFourCubeProjection e x
  obtain ⟨q, hq, hd⟩ := hFar p
  refine ⟨coordinateFourCubeVertex B e q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
  rw [coordinateFourCube_dist_split hb]
  change 3 < ((x \ univ.map e) ∆ B).card + (p ∆ q).card
  by_cases hp : p ∈ M
  · have hout : (x \ univ.map e) ∆ B ≠ ∅ := by
      intro hempty
      have heq : x \ univ.map e = B := symmDiff_eq_bot.mp hempty
      apply hx
      refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
      ext a
      by_cases ha : a ∈ (univ : Finset (Fin 4)).map e
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
        simp [p, coordinateFourCubeProjection, coordinateFourCubeVertex, not_mem_fixed hb i]
      · have hb' : a ∈ B ↔ a ∈ x := by rw [← heq]; simp [ha]
        have hnot : a ∉ p.map e :=
          fun hm => ha ((Finset.map_subset_map.mpr (subset_univ p)) hm)
        simp [coordinateFourCubeVertex, hb', hnot]
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hout)
    rw [ite_eq_left hp] at hd
    omega
  · rw [ite_eq_right hp] at hd
    omega

/-- No additional vertex can join the eight-vertex facet at scale three. -/
theorem coordinateFourCubeMarker_maximal {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e))
    {x : Finset α} (hx : x ∉ coordinateFourCubeMarker B e) :
    ∃ y ∈ coordinateFourCubeMarker B e, 3 < (x ∆ y).card :=
  coordinateFourCube_template_far hb fourCubeMarker fourCubeMarker_far hx

theorem coordinateFourCubeVertex_toggle {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e))
    (p q : Finset (Fin 4)) :
    coordinateFourCubeVertex B e p ∆ q.map e = coordinateFourCubeVertex B e (p ∆ q) := by
  ext a
  by_cases ha : a ∈ (univ : Finset (Fin 4)).map e
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    simp only [mem_symmDiff, coordinateFourCubeVertex, mem_union, not_mem_fixed hb i,
      mem_map_coordinate, false_or]
  · have hnot (s : Finset (Fin 4)) : a ∉ s.map e :=
      fun h => ha (Finset.map_subset_map.mpr (subset_univ s) h)
    simp [coordinateFourCubeVertex, mem_symmDiff, hnot]

private theorem symmDiff_toggle_pair {α : Type*} [DecidableEq α] (X Y toggle : Finset α) :
    (X ∆ toggle) ∆ (Y ∆ toggle) = X ∆ Y := by
  rw [← symmDiff_assoc, symmDiff_right_comm X toggle Y, symmDiff_symmDiff_cancel_right]

/-- Translate the marked facet by toggling the selected varying coordinates. -/
def translatedCoordinateFourCubeMarker {α : Type*} [DecidableEq α]
    (B : Finset α) (e : Fin 4 ↪ α) (p : Finset (Fin 4)) : Finset (Finset α) :=
  (coordinateFourCubeMarker B e).image (fun X => X ∆ p.map e)

theorem coordinateFourCubeVertex_mem_translatedMarker {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e)) (p : Finset (Fin 4)) :
    coordinateFourCubeVertex B e p ∈ translatedCoordinateFourCubeMarker B e p := by
  refine Finset.mem_image.mpr ⟨coordinateFourCubeVertex B e ∅, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨∅, fourCubeMarker_mem_empty, rfl⟩
  · have hemp : (∅ : Finset (Fin 4)) ∆ p = p := by ext a; simp [mem_symmDiff]
    change coordinateFourCubeVertex B e ∅ ∆ p.map e = _
    rw [coordinateFourCubeVertex_toggle hb, hemp]

theorem translatedCoordinateFourCubeMarker_maximal {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e)) (p : Finset (Fin 4))
    {X : Finset α} (hX : X ∉ translatedCoordinateFourCubeMarker B e p) :
    ∃ Y ∈ translatedCoordinateFourCubeMarker B e p, 3 < (X ∆ Y).card := by
  let t (W : Finset α) := W ∆ p.map e
  have ht : Function.Involutive t := fun W => symmDiff_symmDiff_cancel_right (p.map e) W
  have hn : t X ∉ coordinateFourCubeMarker B e :=
    fun h => hX (Finset.mem_image.mpr ⟨t X, h, ht X⟩)
  obtain ⟨Y, hY, hfar⟩ := coordinateFourCubeMarker_maximal hb hn
  refine ⟨t Y, Finset.mem_image_of_mem t hY, ?_⟩
  have hd := symmDiff_toggle_pair (t X) Y (p.map e)
  change t (t X) ∆ t Y = t X ∆ Y at hd
  rw [← hd, ht X] at hfar
  exact hfar

/-- Every vertex of a coordinate four-cube lies on an eight-vertex facet of
the scale-three ambient complex contained in that cube. -/
theorem exists_coordinateFourCubeMarker_through {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e)) (p : Finset (Fin 4)) :
    ∃ F : Finset (Finset α), F.card = 8 ∧ coordinateFourCubeVertex B e p ∈ F ∧
      (∀ X ∈ F, X ∈ Set.range (coordinateFourCubeVertex B e)) ∧
      (∀ X ∈ F, ∀ Y ∈ F, (X ∆ Y).card ≤ 3) ∧
      ∀ X ∉ F, ∃ Y ∈ F, 3 < (X ∆ Y).card := by
  let t (X : Finset α) := X ∆ p.map e
  have ht : Function.Involutive t := fun X => symmDiff_symmDiff_cancel_right (p.map e) X
  let F := translatedCoordinateFourCubeMarker B e p
  refine ⟨F, ?_, coordinateFourCubeVertex_mem_translatedMarker hb p, ?_, ?_,
    fun X => translatedCoordinateFourCubeMarker_maximal hb p (X := X)⟩
  · change ((coordinateFourCubeMarker B e).image t).card = 8
    rw [Finset.card_image_of_injective _ ht.injective, coordinateFourCubeMarker_card hb]
  · intro X hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hY
    exact ⟨q ∆ p, (coordinateFourCubeVertex_toggle hb q p).symm⟩
  · intro X hX Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hY
    rw [symmDiff_toggle_pair]
    exact coordinateFourCubeMarker_diameter hb hA hC


def fourCubeScaleThreeGraph : SimpleGraph (Finset (Fin 4)) where
  Adj p q := p ≠ q ∧ (p ∆ q).card ≤ 3
  symm.symm p q h := ⟨h.1.symm, by simpa only [symmDiff_comm] using h.2⟩
  loopless.irrefl p h := h.1 rfl

/-- Translation in the four-cube preserves every scale-three edge. -/
def fourCubeScaleThreeToggle (p : Finset (Fin 4)) :
    fourCubeScaleThreeGraph ≃g fourCubeScaleThreeGraph := by
  let t (W : Finset (Fin 4)) := W ∆ p
  have ht : Function.Involutive t := fun W => symmDiff_symmDiff_cancel_right p W
  refine ⟨⟨t, t, ht, ht⟩, ?_⟩
  intro X Y
  change t X ≠ t Y ∧ (t X ∆ t Y).card ≤ 3 ↔ X ≠ Y ∧ (X ∆ Y).card ≤ 3
  rw [symmDiff_toggle_pair X Y p, ht.injective.ne_iff]

/-- The scale-three graph of the four-cube is the eight-axis cross-polytope graph. -/
noncomputable def fourCubeScaleThreeGraphIso : crossPolytopeGraph 7 ≃g fourCubeScaleThreeGraph := by
  let e : Fin 8 ≃ fourCubeMarker := (Fintype.equivFinOfCardEq (by simp)).symm
  let iso := (Equiv.prodCongr e (Equiv.refl Bool)).trans fourCubeOppositePairEquiv
  refine ⟨iso, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩
  change iso (i, b) ≠ iso (j, c) ∧ (iso (i, b) ∆ iso (j, c)).card ≤ 3 ↔ i ≠ j
  rw [fourCube_symmDiff_card_le_three]
  have ho : ∀ i b, univ \ iso (i,b) = iso (i,!b) := by
    intro i b
    cases b <;> simp [iso, fourCubeOppositePairEquiv]
  rw [ho]
  constructor
  · rintro ⟨hd, hnd⟩ he
    subst j
    cases b <;> cases c <;> simp_all
  · intro hn
    exact ⟨fun h => hn (congrArg Prod.fst (iso.injective h)),
      fun h => hn (congrArg Prod.fst (iso.injective h)).symm⟩


/-- Projecting to four coordinates does not increase Hamming distance. -/
theorem coordinateFourCubeProjection_dist_le {α : Type*} [DecidableEq α]
    (e : Fin 4 ↪ α) (x y : Finset α) :
    (coordinateFourCubeProjection e x ∆ coordinateFourCubeProjection e y).card ≤
      (x ∆ y).card := by
  rw [← Finset.card_map e]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  simpa [coordinateFourCubeProjection, Finset.mem_symmDiff] using hi

theorem coordinateFourCubeProjection_vertex {α : Type*} [DecidableEq α]
    {B : Finset α} {e : Fin 4 ↪ α} (hb : Disjoint B (univ.map e)) (p : Finset (Fin 4)) :
    coordinateFourCubeProjection e (coordinateFourCubeVertex B e p) = p := by
  ext i
  simp [coordinateFourCubeProjection, coordinateFourCubeVertex, not_mem_fixed hb i]


private theorem fourCubeMarker_contains_each_coordinate :
    ∀ i : Fin 4, ∃ p : Finset (Fin 4), p ∈ fourCubeMarker ∧ i ∈ p := by
  intro i
  let j : Fin 4 := if i = 0 then 1 else 0
  have hj : j ≠ 3 := by
    dsimp [j]
    split <;> omega
  have hij : i ≠ j := by
    by_cases h : i = 0 <;> simp [j, h]
  refine ⟨univ ∆ {j}, (fourCubeMarker_toggle univ hj).mpr fourCubeMarker_mem_univ, ?_⟩
  simp [Finset.mem_symmDiff, hij]

/-- The selected simplex has the entire four-cube as its cubical hull. If it
occurs in another coordinate four-cube, the two cubes have the same fixed
ones and the same set of varying coordinates. -/
theorem coordinateFourCubeMarker_separates_cubes {α : Type*} [DecidableEq α]
    {B B' : Finset α} {e e' : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e))
    (h : ∀ x ∈ coordinateFourCubeMarker B e, x ∈ Set.range (coordinateFourCubeVertex B' e')) :
    B = B' ∧ univ.map e = univ.map e' := by
  have hB : B ∈ coordinateFourCubeMarker B e :=
    Finset.mem_image.mpr ⟨∅, fourCubeMarker_mem_empty, by simp [coordinateFourCubeVertex]⟩
  obtain ⟨p0, hp0⟩ := h B hB
  have hv : univ.map e ⊆ univ.map e' := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    by_contra hnot
    obtain ⟨p, hp, hi⟩ := fourCubeMarker_contains_each_coordinate i
    obtain ⟨q, hq⟩ := h _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hpne : e i ∉ (p0.map e') := fun hmem =>
      hnot ((Finset.map_subset_map.mpr (subset_univ p0)) hmem)
    have hqne : e i ∉ (q.map e') := fun hmem =>
      hnot ((Finset.map_subset_map.mpr (subset_univ q)) hmem)
    have hnotB' : e i ∉ B' := by
      intro hmem
      apply not_mem_fixed hb i
      rw [← hp0]
      exact Finset.mem_union_left _ hmem
    have hmem : e i ∈ coordinateFourCubeVertex B e p :=
      Finset.mem_union_right _ ((mem_map_coordinate e p i).mpr hi)
    rw [← hq] at hmem
    simp [coordinateFourCubeVertex, hnotB', hqne] at hmem
  have heq : univ.map e = univ.map e' := Finset.eq_of_subset_of_card_le hv (by simp)
  refine ⟨?_, heq⟩
  have hp0empty : p0.map e' = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have have' : a ∈ univ.map e' := Finset.map_subset_map.mpr (subset_univ p0) ha
    have hab : a ∈ B := by rw [← hp0]; exact Finset.mem_union_right _ ha
    exact Finset.disjoint_left.mp hb hab (heq ▸ have')
  simpa [coordinateFourCubeVertex, hp0empty] using hp0.symm

/-- A translated marked facet still identifies its coordinate cube. -/
theorem translatedCoordinateFourCubeMarker_separates_cubes {α : Type*} [DecidableEq α]
    {B B' : Finset α} {e e' : Fin 4 ↪ α}
    (hb : Disjoint B (univ.map e)) (hb' : Disjoint B' (univ.map e'))
    (p : Finset (Fin 4))
    (h : ∀ X ∈ translatedCoordinateFourCubeMarker B e p,
      X ∈ Set.range (coordinateFourCubeVertex B' e')) :
    B = B' ∧ univ.map e = univ.map e' := by
  obtain ⟨p', hp'⟩ := h _ (coordinateFourCubeVertex_mem_translatedMarker hb p)
  have hdirs : univ.map e ⊆ univ.map e' := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    by_contra hn
    obtain ⟨q, hq, hi⟩ := fourCubeMarker_contains_each_coordinate i
    have hmem : coordinateFourCubeVertex B e (q ∆ p) ∈ translatedCoordinateFourCubeMarker B e p := by
      rw [translatedCoordinateFourCubeMarker]
      apply Finset.mem_image.mpr
      refine ⟨coordinateFourCubeVertex B e q, ?_, coordinateFourCubeVertex_toggle hb q p⟩
      rw [coordinateFourCubeMarker]
      exact Finset.mem_image_of_mem _ hq
    obtain ⟨q', hq'⟩ := h _ hmem
    have hconst (W : Finset (Fin 4)) :
        e i ∈ coordinateFourCubeVertex B' e' W ↔ e i ∈ B' := by
      have hnot : e i ∉ W.map e' :=
        fun hm => hn (Finset.map_subset_map.mpr (subset_univ W) hm)
      simp [coordinateFourCubeVertex, hnot]
    have hsame : e i ∈ coordinateFourCubeVertex B e p ↔
        e i ∈ coordinateFourCubeVertex B e (q ∆ p) := by
      rw [← hp', ← hq']
      exact (hconst p').trans (hconst q').symm
    simp only [coordinateFourCubeVertex, mem_union, not_mem_fixed hb i, false_or,
      mem_map_coordinate, mem_symmDiff, hi, true_and, not_true_eq_false, false_or, and_false] at hsame
    by_cases hp : i ∈ p <;> simp [hp] at hsame
  have heq : univ.map e = univ.map e' := Finset.eq_of_subset_of_card_le hdirs (by simp)
  have hbase (C : Finset α) (f : Fin 4 ↪ α) (hc : Disjoint C (univ.map f))
      (q : Finset (Fin 4)) : coordinateFourCubeVertex C f q \ univ.map f = C := by
    ext a
    have hq : q.map f ⊆ univ.map f := Finset.map_subset_map.mpr (subset_univ _)
    rw [coordinateFourCubeVertex, mem_sdiff, mem_union]
    constructor
    · rintro ⟨ha | ha, hn⟩
      · exact ha
      · exact (hn (hq ha)).elim
    · exact fun ha => ⟨Or.inl ha, fun hn => Finset.disjoint_left.mp hc ha hn⟩
  refine ⟨?_, heq⟩
  rw [← hbase B e hb p, ← hbase B' e' hb' p', heq, hp']

/-- The positive vertices of the chosen opposite pairs are exactly the
vertices of the distinguished maximal simplex. -/
theorem fourCubeScaleThreeGraphIso_image_true :
    (univ : Finset (Fin 8)).image (fun i => fourCubeScaleThreeGraphIso (i, true)) =
      fourCubeMarker := by
  let e : Fin 8 ≃ fourCubeMarker := (Fintype.equivFinOfCardEq (by simp)).symm
  have he (i : Fin 8) : fourCubeScaleThreeGraphIso (i, true) = (e i).val := rfl
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, he]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).prop
  · intro hp
    exact ⟨e.symm ⟨p,hp⟩, congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)⟩

/-- Choosing one vertex from each opposite pair gives a facet of the
scale-three clique complex of the four-cube. -/
theorem fourCubeScaleThree_selected_face (b : Fin 8 → Bool) :
    (univ : Finset (Fin 8)).image (fun i => fourCubeScaleThreeGraphIso (i, b i)) ∈
      cliqueComplex fourCubeScaleThreeGraph := by
  refine ⟨Finset.univ_nonempty.image _, ?_⟩
  intro x hx y hy hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact fourCubeScaleThreeGraphIso.map_adj_iff.mpr (fun he : i = j => by
    subst j
    exact hne rfl)


/-- Cardinality, then increasing lexicographic order on the selected coordinates.
The dual colex order reads the first changed coordinate and puts the set
containing that coordinate first. -/
def scaleThreeFiltrationKey {α : Type*} (A : Finset α) :
    Lex (ℕ × (Colex (Finset αᵒᵈ))ᵒᵈ) :=
  toLex (A.card, OrderDual.toDual (toColex (show Finset αᵒᵈ from A)))

theorem scaleThreeFiltrationKey_injective {α : Type*} :
    Function.Injective (scaleThreeFiltrationKey (α := α)) := by
  intro A B h
  exact toColex.injective (OrderDual.toDual.injective (congrArg Prod.snd (toLex.injective h)))

/-- The family present immediately before inserting `A`. -/
def scaleThreeEarlierFamily {α : Type*} [LinearOrder α] (A : Finset α) : Set (Finset α) :=
  {B | scaleThreeFiltrationKey B < scaleThreeFiltrationKey A}

/-- The family including the newly inserted vertex. -/
def scaleThreePrefix {α : Type*} [LinearOrder α] (A : Finset α) : Set (Finset α) :=
  {B | scaleThreeFiltrationKey B ≤ scaleThreeFiltrationKey A}

theorem scaleThreePrefix_eq_insert {α : Type*} [LinearOrder α] (A : Finset α) :
    scaleThreePrefix A = insert A (scaleThreeEarlierFamily A) := by
  ext B
  simp [scaleThreePrefix, scaleThreeEarlierFamily, le_iff_lt_or_eq,
    scaleThreeFiltrationKey_injective.eq_iff, or_comm]

theorem scaleThreeEarlierFamily_downClosed {α : Type*} [LinearOrder α] (A : Finset α) :
    DownClosed (scaleThreeEarlierFamily A) := by
  intro B C hB hCB
  change scaleThreeFiltrationKey B < scaleThreeFiltrationKey A at hB
  rcases hCB.eq_or_ssubset with rfl | hlt
  · exact hB
  · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Finset.card_lt_card hlt))).trans hB

private theorem scaleThreeFiltrationKey_lt_of_card_lt {α : Type*} [LinearOrder α]
    {A B : Finset α} (h : A.card < B.card) : scaleThreeFiltrationKey A < scaleThreeFiltrationKey B :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- The filtration order is nondecreasing in the size of its vertex sets. -/
theorem scaleThreeFiltrationKey_card_le {α : Type*} [LinearOrder α]
    {A B : Finset α} (h : scaleThreeFiltrationKey A ≤ scaleThreeFiltrationKey B) :
    A.card ≤ B.card := by
  by_contra! h'
  exact (not_lt_of_ge h) (scaleThreeFiltrationKey_lt_of_card_lt h')

private theorem scaleThree_swap_lt_iff {α : Type*} [LinearOrder α] {A B : Finset α} {i j : α}
    (hi : A \ B = {i}) (hj : B \ A = {j}) (hcard : B.card = A.card) :
    scaleThreeFiltrationKey B < scaleThreeFiltrationKey A ↔ j < i := by
  rw [scaleThreeFiltrationKey, scaleThreeFiltrationKey, Prod.Lex.toLex_lt_toLex]
  simp only [hcard, lt_self_iff_false, true_and, false_or, OrderDual.toDual_lt_toDual]
  change toColex (show Finset αᵒᵈ from A) < toColex (show Finset αᵒᵈ from B) ↔ _
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  change (∃ x, x ∈ B ∧ x ∉ A ∧ ∀ y, y ∈ A → y ∉ B → x < y) ↔ _
  have hj' : j ∈ B \ A := hj.symm ▸ Finset.mem_singleton_self j
  have hi' : i ∈ A \ B := hi.symm ▸ Finset.mem_singleton_self i
  constructor
  · rintro ⟨x, hxB, hxA, hx⟩
    have hxj : x = j := Finset.mem_singleton.mp (hj ▸ Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
    exact hxj ▸ hx i (Finset.mem_sdiff.mp hi').1 (Finset.mem_sdiff.mp hi').2
  · intro h
    refine ⟨j, (Finset.mem_sdiff.mp hj').1, (Finset.mem_sdiff.mp hj').2, ?_⟩
    intro y hyA hyB
    have hyi : y = i := Finset.mem_singleton.mp (hi ▸ Finset.mem_sdiff.mpr ⟨hyA, hyB⟩)
    exact hyi.symm ▸ h

/-- In coordinates translated by `A`, its earlier link consists of nonempty
subsets of `A` of size at most three and the layers with one outside coordinate.
The layer at `j` has all two-element deletions, and one-element deletions of
indices greater than `j`. -/
def scaleThreeTranslatedLink {α : Type*} [LinearOrder α] (A : Finset α) : Set (Finset α) :=
  {F | (F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3) ∨ ∃ j ∉ A, ∃ P ⊆ A,
    F = insert j P ∧ (P.card = 2 ∨ ∃ i ∈ A, j < i ∧ P = {i})}

private theorem scaleThree_sdiff_card_relations {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card = (A \ B).card + (B \ A).card ∧
      A.card + (B \ A).card = B.card + (A \ B).card := by
  constructor
  · rw [symmDiff, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  · have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hB
    omega

private theorem scaleThree_sdiff_union_eq_insert {α : Type*} [DecidableEq α] {A B : Finset α} {j : α}
    (h : B \ A = {j}) : A ∆ B = insert j (A \ B) := by
  rw [symmDiff, h, Finset.union_comm, Finset.singleton_union]

theorem mem_scaleThreeTranslatedLink_iff {α : Type*} [LinearOrder α] {A B : Finset α} :
    B ∆ A ∈ scaleThreeTranslatedLink A ↔
      B ∈ scaleThreeEarlierFamily A ∧ (B ∆ A).card ≤ 3 := by
  have ⟨hd, hc⟩ := scaleThree_sdiff_card_relations B A
  constructor
  · rintro (⟨hsub, hne, hsmall⟩ | ⟨j, hj, P, hP, he, h⟩)
    · have hBA : B ⊆ A := by
        intro x hx
        by_contra hxA
        exact hxA (hsub (Finset.mem_symmDiff.mpr (Or.inl ⟨hx, hxA⟩)))
      have hn : B ≠ A := (symmDiff_nonempty.mp hne)
      exact ⟨scaleThreeFiltrationKey_lt_of_card_lt (Finset.card_lt_card (hBA.ssubset_of_ne hn)), hsmall⟩
    · have hjB : B \ A = {j} := by
        ext x
        rw [Finset.mem_singleton, Finset.mem_sdiff]
        constructor
        · intro hx
          have hx' : x ∈ insert j P := he ▸ Finset.mem_symmDiff.mpr (Or.inl hx)
          exact (Finset.mem_insert.mp hx').resolve_right (fun hp => hx.2 (hP hp))
        · intro hx
          subst x
          have hmem : j ∈ B ∆ A := he.symm ▸ Finset.mem_insert_self _ _
          exact ⟨((Finset.mem_symmDiff.mp hmem).resolve_right (fun h => hj h.1)).1, hj⟩
      have hdel : A \ B = P := by
        ext x
        rw [Finset.mem_sdiff]
        constructor
        · intro hx
          have hx' : x ∈ insert j P := he ▸ Finset.mem_symmDiff.mpr (Or.inr hx)
          exact (Finset.mem_insert.mp hx').resolve_left (fun h => hj (h ▸ hx.1))
        · intro hx
          have hmem : x ∈ B ∆ A := he.symm ▸ Finset.mem_insert_of_mem hx
          exact (Finset.mem_symmDiff.mp hmem).resolve_left (fun h => h.2 (hP hx))
      rw [hjB, hdel, Finset.card_singleton] at hd hc
      rcases h with hp | ⟨i, _, hji, rfl⟩
      · rw [hp] at hd hc
        exact ⟨scaleThreeFiltrationKey_lt_of_card_lt (by omega), by omega⟩
      · rw [Finset.card_singleton] at hd hc
        exact ⟨(scaleThree_swap_lt_iff hdel hjB (by omega)).mpr hji, by omega⟩
  · rintro ⟨hlt, hdist⟩
    change scaleThreeFiltrationKey B < scaleThreeFiltrationKey A at hlt
    have hle := scaleThreeFiltrationKey_card_le hlt.le
    have hne : B ≠ A := fun h => lt_irrefl _ (h ▸ hlt)
    by_cases hBA : B ⊆ A
    · refine Or.inl ⟨?_, symmDiff_nonempty.mpr hne, hdist⟩
      intro x hx
      exact (Finset.mem_symmDiff.mp hx).elim (fun h => hBA h.1) And.left
    · have hpos : 0 < (B \ A).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hBA)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B \ A).card = 1 by omega)
      have hj' : j ∈ B \ A := hj.symm ▸ Finset.mem_singleton_self j
      rw [hj, Finset.card_singleton] at hc hd
      refine Or.inr ⟨j, (Finset.mem_sdiff.mp hj').2, A \ B, Finset.sdiff_subset,
        symmDiff_comm B A ▸ scaleThree_sdiff_union_eq_insert hj, ?_⟩
      by_cases htwo : (A \ B).card = 2
      · exact Or.inl htwo
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (A \ B).card = 1 by omega)
        have hi' : i ∈ A \ B := hi.symm ▸ Finset.mem_singleton_self i
        rw [hi, Finset.card_singleton] at hc
        exact Or.inr ⟨i, (Finset.mem_sdiff.mp hi').1,
          (scaleThree_swap_lt_iff hi hj (by omega)).mp hlt, hi⟩

/-- The vertex inserted at the current stage of the full-cube filtration. -/
def scaleThreePrefixApex {α : Type*} [LinearOrder α] (A : Finset α) : scaleThreePrefix A :=
  ⟨A, by exact le_rfl (a := scaleThreeFiltrationKey A)⟩

/-- Translation by the apex identifies the actual prefix link with the
complex on the classified deletion and replacement vertices. -/
noncomputable def scaleThreePrefixLinkIso {α : Type*} [LinearOrder α] (A : Finset α) :
    AbstractComplexIso (vertexLink (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A))
      (scaleThreeRipsComplex (scaleThreeTranslatedLink A)) := by
  let G := scaleThreeRipsGraph (scaleThreePrefix A)
  let a := scaleThreePrefixApex A
  let e : LinkVertex (cliqueComplex G) a ≃ scaleThreeTranslatedLink A :=
    { toFun := fun v => by
        have hv := (mem_cliqueLinkVertex_iff_adj G a v.val).mp v.prop
        have hvle : scaleThreeFiltrationKey v.val.val ≤ scaleThreeFiltrationKey A := v.val.prop
        have hvne : v.val.val ≠ A := fun h => v.prop.1 (Subtype.ext h)
        have hlt : scaleThreeFiltrationKey v.val.val < scaleThreeFiltrationKey A :=
          lt_of_le_of_ne hvle (fun h => hvne (scaleThreeFiltrationKey_injective h))
        have hdist : (A ∆ v.val.val).card ≤ 3 := hv.2
        exact ⟨v.val.val ∆ A, mem_scaleThreeTranslatedLink_iff.mpr
          ⟨hlt, symmDiff_comm A v.val.val ▸ hdist⟩⟩
      invFun := fun F => by
        have hF : (F.val ∆ A) ∆ A ∈ scaleThreeTranslatedLink A := by simp
        obtain ⟨hlt, hdist⟩ := mem_scaleThreeTranslatedLink_iff.mp hF
        change scaleThreeFiltrationKey (F.val ∆ A) < scaleThreeFiltrationKey A at hlt
        let v : scaleThreePrefix A := ⟨F.val ∆ A, hlt.le⟩
        refine ⟨v, (mem_cliqueLinkVertex_iff_adj G a v).mpr ⟨?_, ?_⟩⟩
        · intro h
          have he : A = F.val ∆ A := congrArg Subtype.val h
          rw [← he] at hlt
          exact (lt_irrefl _) hlt
        · exact symmDiff_comm (F.val ∆ A) A ▸ hdist
      left_inv := fun v => Subtype.ext (Subtype.ext (symmDiff_symmDiff_cancel_right A v.val.val))
      right_inv := fun F => Subtype.ext (symmDiff_symmDiff_cancel_right A F.val) }
  let g : G.induce {v | v ≠ a ∧ insert a ({v} : Finset (scaleThreePrefix A)) ∈ cliqueComplex G} ≃g
      scaleThreeRipsGraph (scaleThreeTranslatedLink A) := by
    refine ⟨e, ?_⟩
    intro x y
    change (e x ≠ e y ∧ ((x.val.val ∆ A) ∆ (y.val.val ∆ A)).card ≤ 3) ↔
      (x.val ≠ y.val ∧ (x.val.val ∆ y.val.val).card ≤ 3)
    rw [symmDiff_toggle_pair]
    exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))
  refine ⟨e, fun S => ?_⟩
  exact ((cliqueComplexIsoOfGraphIso g).map_face_iff S).trans
    (Iff.of_eq (congrArg (fun L : AbstractSimplicialComplex (LinkVertex (cliqueComplex G) a) => S ∈ L)
      (vertexLink_cliqueComplex_eq G a).symm))

/-- The size-at-most-three stage of the full-cube filtration is contractible. -/
theorem scaleThreeRips_cardAtMostThree_contractible {α : Type*} [DecidableEq α] [Fintype α] :
    ContractibleSpace (geometricRealization
      (scaleThreeRipsComplex {B : Finset α | B.card ≤ 3})) := by
  let v : {B : Finset α | B.card ≤ 3} := ⟨∅, by simp⟩
  apply scaleThreeRips_contractible_of_center v
  intro x
  change ((⊥ : Finset α) ∆ x.val).card ≤ 3
  rw [bot_symmDiff]
  exact x.prop


private theorem dist_add_inter {α : Type*} [DecidableEq α] (P Q : Finset α) :
    (P ∆ Q).card + 2 * (P ∩ Q).card = P.card + Q.card := by
  have hP := Finset.card_sdiff_add_card_inter P Q
  have hQ := Finset.card_sdiff_add_card_inter Q P
  rw [inter_comm Q P] at hQ
  have he : (P ∆ Q).card = (P \ Q).card + (Q \ P).card := by
    rw [symmDiff, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  omega

private theorem dist_insert_right {α : Type*} [DecidableEq α] (P Q : Finset α) {j : α}
    (hjP : j ∉ P) (hjQ : j ∉ Q) :
    (P ∆ insert j Q).card = (P ∆ Q).card + 1 := by
  have he : P ∆ insert j Q = insert j (P ∆ Q) := by
    ext x
    by_cases h : x = j
    · subst x
      simp [Finset.mem_symmDiff, hjP]
    · simp [Finset.mem_symmDiff, h]
  rw [he, Finset.card_insert_of_notMem]
  simp [Finset.mem_symmDiff, hjP, hjQ]

private theorem dist_insert_insert {α : Type*} [DecidableEq α] (P Q : Finset α) {j k : α}
    (hj : j ∉ P) (hj' : j ∉ Q) (hk : k ∉ P) (hk' : k ∉ Q) (hjk : j ≠ k) :
    (insert k P ∆ insert j Q).card = (P ∆ Q).card + 2 := by
  rw [dist_insert_right _ _ (by simp [hjk, hj]) hj', symmDiff_comm (insert k P),
    dist_insert_right _ _ hk' hk, symmDiff_comm Q P]

/-- Earlier link vertices outside the current layer that are adjacent to
every vertex of the simplex represented by its deletion sets. -/
def scaleThreeLayerCommonNeighbors {α : Type*} [LinearOrder α] (A : Finset α) (j : α)
    (C : Finset (Finset α)) : Set (Finset α) :=
  {Q | Q ∈ scaleThreeTranslatedLink A ∧ j ∉ Q ∧ ∀ P ∈ C, (Q ∆ insert j P).card ≤ 3}

private theorem pair_eq_of_inter_disjoint {α : Type*} [DecidableEq α] {R S P : Finset α} {x y : α}
    (hP : P.card = 2) (hRS : Disjoint R S) (hx : x ∈ R ∩ P) (hy : y ∈ S ∩ P) : P = {x, y} := by
  obtain ⟨hxR, hxP⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyS, hyP⟩ := Finset.mem_inter.mp hy
  have hne : x ≠ y := fun he => Finset.disjoint_left.mp hRS hxR (he ▸ hyS)
  exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hxP (Finset.singleton_subset_iff.mpr hyP))
    (by simp [hP, hne])).symm

private theorem common_pair_center_of_crossing {α : Type*} [DecidableEq α]
    (C : Finset (Finset α)) (hpair : ∃ P ∈ C, P.card = 2)
    (hcl : ∀ P ∈ C, ∀ Q ∈ C, (P ∆ Q).card ≤ 3) {R S : Finset α}
    (hRS : Disjoint R S) (hcross : ∀ P ∈ C, P.card = 2 → (R ∩ P).Nonempty ∧ (S ∩ P).Nonempty) :
    ∃ a, ∀ P ∈ C, P.card = 2 → a ∈ P := by
  by_contra! hno
  obtain ⟨P, hPC, hP2⟩ := hpair
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcross P hPC hP2
  obtain ⟨P₁, h₁, h₁c, ha₁⟩ := hno a
  obtain ⟨P₂, h₂, h₂c, hb₂⟩ := hno b
  have hPab : P = {a, b} := pair_eq_of_inter_disjoint hP2 hRS ha hb
  have hinter (X Y : Finset α) (hX : X ∈ C) (hY : Y ∈ C) (hXc : X.card = 2) (hYc : Y.card = 2) :
      (X ∩ Y).Nonempty := Finset.card_pos.mp (by have := dist_add_inter X Y; have := hcl X hX Y hY; omega)
  have hb₁ : b ∈ P₁ := by
    obtain ⟨z, hz⟩ := hinter P P₁ hPC h₁ hP2 h₁c
    rw [hPab, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    exact (hz.1.resolve_left (fun he => ha₁ (he ▸ hz.2))) ▸ hz.2
  have ha₂ : a ∈ P₂ := by
    obtain ⟨z, hz⟩ := hinter P P₂ hPC h₂ hP2 h₂c
    rw [hPab, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    exact (hz.1.resolve_right (fun he => hb₂ (he ▸ hz.2))) ▸ hz.2
  obtain ⟨x, hx⟩ := (hcross P₁ h₁ h₁c).1
  obtain ⟨y, hy⟩ := (hcross P₂ h₂ h₂c).2
  have hP1xb := pair_eq_of_inter_disjoint h₁c hRS hx (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).1, hb₁⟩)
  have hP2ay := pair_eq_of_inter_disjoint h₂c hRS (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, ha₂⟩) hy
  obtain ⟨z, hz⟩ := hinter P₁ P₂ h₁ h₂ h₁c h₂c
  have hz1 := (Finset.mem_inter.mp hz).1
  have hz2 := (Finset.mem_inter.mp hz).2
  rw [hP1xb, Finset.mem_insert, Finset.mem_singleton] at hz1
  rw [hP2ay, Finset.mem_insert, Finset.mem_singleton] at hz2
  rcases hz1 with rfl | rfl
  · rcases hz2 with he | he
    · exact ha₁ (he ▸ (Finset.mem_inter.mp hx).2)
    · exact Finset.disjoint_left.mp hRS (Finset.mem_inter.mp hx).1 (he ▸ (Finset.mem_inter.mp hy).1)
  · exact hb₂ ((Finset.mem_inter.mp hz).2)

/-- For an outside layer, every nonempty common neighborhood of one of its
simplices in the other layers has a cone vertex among the deletion vertices. -/
theorem scaleThreeLayerCommonNeighbors_exists_center {α : Type*} [LinearOrder α]
    {A : Finset α} {j : α} (hj : j ∉ A) {C : Finset (Finset α)} (hC : C.Nonempty)
    (hsub : ∀ P ∈ C, P ⊆ A) (hcard : ∀ P ∈ C, P.card = 2 ∨ P.card = 1)
    (hcl : ∀ P ∈ C, ∀ Q ∈ C, (P ∆ Q).card ≤ 3)
    (hne : (scaleThreeLayerCommonNeighbors A j C).Nonempty) :
    ∃ c ∈ scaleThreeLayerCommonNeighbors A j C, c ⊆ A ∧
      ∀ Q ∈ scaleThreeLayerCommonNeighbors A j C, (c ∆ Q).card ≤ 3 := by
  have hdist (Q : Finset α) (hQ : Q ∈ scaleThreeLayerCommonNeighbors A j C)
      (P : Finset α) (hP : P ∈ C) : (Q ∆ P).card ≤ 2 := by
    have h := hQ.2.2 P hP
    rw [dist_insert_right _ _ hQ.2.1 (fun h => hj (hsub P hP h))] at h
    omega
  have hdist' {k} {R : Finset α} (hk : k ∉ A) (hR : R ⊆ A)
      (hQ : insert k R ∈ scaleThreeLayerCommonNeighbors A j C)
      (P : Finset α) (hP : P ∈ C) : (R ∆ P).card ≤ 1 := by
    have h := hQ.2.2 P hP
    have hjk : j ≠ k := fun he => hQ.2.1 (he ▸ Finset.mem_insert_self _ _)
    rw [dist_insert_insert _ _ (fun h => hj (hR h)) (fun h => hj (hsub P hP h))
      (fun h => hk (hR h)) (fun h => hk (hsub P hP h)) hjk] at h
    omega
  have houtCard {R : Finset α} {k : α} (h : R.card = 2 ∨ ∃ i ∈ A, k < i ∧ R = {i}) :
      R.card = 2 ∨ R.card = 1 := by
    rcases h with h | ⟨_, _, _, rfl⟩
    · exact Or.inl h
    · simp
  by_cases hstar : ∃ a ∈ A, (∀ P ∈ C, P.card = 2 → a ∈ P) ∧ (∃ P ∈ C, a ∈ P)
  · obtain ⟨a, ha, hall, P₀, hP₀, haP₀⟩ := hstar
    let c : Finset α := {a}
    have hcA : c ⊆ A := Finset.singleton_subset_iff.mpr ha
    have hcj : j ∉ c := by simp [c, show j ≠ a from fun h => hj (h ▸ ha)]
    have hcinter {P : Finset α} (haP : a ∈ P) : 0 < (c ∩ P).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, haP⟩⟩
    have hcc : c.card = 1 := Finset.card_singleton a
    refine ⟨c, ⟨Or.inl ⟨hcA, Finset.singleton_nonempty _, by omega⟩, hcj, ?_⟩, hcA, ?_⟩
    · intro P hP
      rw [dist_insert_right _ _ hcj (fun h => hj (hsub P hP h))]
      have h := dist_add_inter c P
      rcases hcard P hP with hP2 | hP1
      · have := hcinter (hall P hP hP2)
        omega
      · omega
    · intro Q hQ
      have hd := dist_add_inter c Q
      rcases hQ.1 with hcore | ⟨k, hk, R, hR, rfl, hsize⟩
      · rcases le_or_gt Q.card 2 with h | h
        · omega
        · have hb := hdist Q hQ P₀ hP₀
          have he := dist_add_inter Q P₀
          have hcap : (Q ∩ P₀).card = P₀.card := by
            have := Finset.card_le_card (Finset.inter_subset_right : Q ∩ P₀ ⊆ P₀)
            rcases hcard P₀ hP₀ <;> omega
          have hg := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcap.ge
          have haQ : a ∈ Q := (Finset.mem_inter.mp (hg.symm ▸ haP₀)).1
          have := hcinter haQ
          omega
      · have hkR : k ∉ R := fun h => hk (hR h)
        have hcardQ := Finset.card_insert_of_notMem hkR
        rcases houtCard hsize with hR2 | hR1
        · have hb := hdist' hk hR hQ P₀ hP₀
          have he := dist_add_inter R P₀
          have hcap : (R ∩ P₀).card = P₀.card := by
            have := Finset.card_le_card (Finset.inter_subset_right : R ∩ P₀ ⊆ P₀)
            rcases hcard P₀ hP₀ <;> omega
          have hg := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcap.ge
          have haR : a ∈ R := (Finset.mem_inter.mp (hg.symm ▸ haP₀)).1
          have := hcinter (P := insert k R) (Finset.mem_insert_of_mem haR)
          omega
        · omega
  · have hpair : ∃ P ∈ C, P.card = 2 := by
      by_contra! hnone
      obtain ⟨P, hP⟩ := hC
      have hp := (hcard P hP).resolve_left (hnone P hP)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hp
      have ha := hsub _ hP (Finset.mem_singleton_self a)
      exact hstar ⟨a, ha, fun Q hQ he => (hnone Q hQ he).elim, _, hP, Finset.mem_singleton_self _⟩
    obtain ⟨P₀, hP₀, hP₀c⟩ := hpair
    have hno : ¬ ∃ a, ∀ P ∈ C, P.card = 2 → a ∈ P := by
      rintro ⟨a, ha⟩
      have ha₀ := ha P₀ hP₀ hP₀c
      exact hstar ⟨a, hsub P₀ hP₀ ha₀, ha, P₀, hP₀, ha₀⟩
    have hcontains (R : Finset α) (P : Finset α) (hp : P.card = 2)
        (h : (R ∆ P).card ≤ 2) (hR : R.card = 3) : P ⊆ R := by
      have he := dist_add_inter R P
      have hcap : (R ∩ P).card = P.card := by
        have := Finset.card_le_card (Finset.inter_subset_right : R ∩ P ⊆ P)
        omega
      intro a ha
      have hg := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcap.ge
      exact (Finset.mem_inter.mp (hg.symm ▸ ha)).1
    have hcore (Q : Finset α) (hQ : Q ∈ scaleThreeLayerCommonNeighbors A j C) :
        Q ⊆ A ∧ 2 ≤ Q.card ∧ Q.card ≤ 3 := by
      rcases hQ.1 with hq | ⟨k, hk, R, hR, rfl, hsize⟩
      · refine ⟨hq.1, ?_, hq.2.2⟩
        by_contra! hsmall
        have h1 : Q.card = 1 := by
          have := Finset.card_pos.mpr hq.2.1
          omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        apply hno
        refine ⟨a, fun P hP hp => ?_⟩
        have hb := hdist _ hQ P hP
        by_contra haP
        have he : ({a} ∩ P : Finset α) = ∅ := by
          ext x
          simp [haP]
        have h := dist_add_inter ({a} : Finset α) P
        rw [he, Finset.card_empty, Finset.card_singleton] at h
        omega
      · have hc := houtCard hsize
        apply False.elim
        apply hno
        have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hRne
        refine ⟨a, fun P hP hp => ?_⟩
        have hb := hdist' hk hR hQ P hP
        have he := dist_add_inter R P
        have hcap : (R ∩ P).card = R.card := by
          have := Finset.card_le_card (Finset.inter_subset_left : R ∩ P ⊆ R)
          omega
        have hg := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcap.ge
        exact (Finset.mem_inter.mp (hg.symm ▸ ha)).2
    have hmeet (Q : Finset α) (hQ : Q ∈ scaleThreeLayerCommonNeighbors A j C)
        (P : Finset α) (hP : P ∈ C) (hp : P.card = 2) : (Q ∩ P).Nonempty := by
      apply Finset.card_pos.mp
      have := dist_add_inter Q P
      have := hdist Q hQ P hP
      have := (hcore Q hQ).2.1
      omega
    obtain ⟨Q, hQ⟩ := hne
    refine ⟨Q, hQ, (hcore Q hQ).1, ?_⟩
    intro R hR
    have hd := dist_add_inter Q R
    obtain ⟨_, hqLower, hqUpper⟩ := hcore Q hQ
    obtain ⟨_, hrLower, hrUpper⟩ := hcore R hR
    have htrip (T : Finset α) (hT : T ∈ scaleThreeLayerCommonNeighbors A j C)
        (ht : T.card = 3) : P₀ ⊆ T := by
      have hnear := hdist T hT P₀ hP₀
      exact hcontains T P₀ hP₀c hnear ht
    have hpairMeet : (Q ∩ R).Nonempty := by
      by_contra hn
      have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
      exact hno (common_pair_center_of_crossing C ⟨P₀, hP₀, hP₀c⟩ hcl hdisj
        (fun P hP hp => ⟨hmeet Q hQ P hP hp, hmeet R hR P hP hp⟩))
    rcases eq_or_ne Q.card 3 with hq | hq <;> rcases eq_or_ne R.card 3 with hr | hr
    · have hcap := Finset.card_le_card (Finset.subset_inter (htrip Q hQ hq) (htrip R hR hr))
      omega
    all_goals
      have hcap := Finset.card_pos.mpr hpairMeet
      omega


/-- The subfamily of the translated link before the `j` layer. -/
def scaleThreeLinkBeforeLayer {α : Type*} [LinearOrder α] (A : Finset α) (j : α) : Set (Finset α) :=
  {F | F ∈ scaleThreeTranslatedLink A ∧ ∀ k ∈ F, k ∉ A → k < j}

/-- The subfamily of the translated link through the `j` layer. -/
def scaleThreeLinkThroughLayer {α : Type*} [LinearOrder α] (A : Finset α) (j : α) : Set (Finset α) :=
  {F | F ∈ scaleThreeTranslatedLink A ∧ ∀ k ∈ F, k ∉ A → k ≤ j}

private theorem scaleThree_layer_before_subset {α : Type*} [LinearOrder α] (A : Finset α) (j : α) :
    scaleThreeLinkBeforeLayer A j ⊆ scaleThreeLinkThroughLayer A j :=
  fun _ h => ⟨h.1, fun k hk hkn => (h.2 k hk hkn).le⟩

private theorem scaleThree_layer_new_pos {α : Type*} [LinearOrder α] {A F : Finset α} {j : α}
    (hF : F ∈ scaleThreeLinkThroughLayer A j) (hn : F ∉ scaleThreeLinkBeforeLayer A j) :
    j ∈ F := by
  by_contra h
  apply hn
  exact ⟨hF.1, fun k hk hkA => (hF.2 k hk hkA).lt_of_ne (fun he => h (he ▸ hk))⟩

private theorem scaleThree_layer_erase {α : Type*} [LinearOrder α] {A F : Finset α} {j : α}
    (hj : j ∉ A) (hF : F ∈ scaleThreeTranslatedLink A) (hjF : j ∈ F) :
    F.erase j ⊆ A ∧ ((F.erase j).card = 2 ∨ (F.erase j).card = 1) := by
  rcases hF with h | ⟨k, hk, P, hP, rfl, hs⟩
  · exact (hj (h.1 hjF)).elim
  · have he := (Finset.mem_insert.mp hjF).resolve_right (fun h => hj (hP h))
    subst k
    rw [Finset.erase_insert (fun h => hj (hP h))]
    refine ⟨hP, hs.imp_right ?_⟩
    rintro ⟨i, _, _, rfl⟩
    exact Finset.card_singleton i

private theorem scaleThree_layer_dist_erase {α : Type*} [DecidableEq α] {F H : Finset α} {j : α}
    (hjF : j ∈ F) (hjH : j ∈ H) : F.erase j ∆ H.erase j = F ∆ H := by
  ext v
  by_cases hv : v = j
  · subst v
    simp [Finset.mem_symmDiff, hjF, hjH]
  · simp [Finset.mem_symmDiff, hv]

private def scaleThreeLinkLayer_graphIso {α : Type*} [LinearOrder α] (A : Finset α) (j : α) :
    let E := scaleThreeLinkBeforeLayer A j
    let D := scaleThreeLinkThroughLayer A j
    (scaleThreeRipsGraph D).induce {v | v.val ∈ E} ≃g scaleThreeRipsGraph E := by
  let E := scaleThreeLinkBeforeLayer A j
  let D := scaleThreeLinkThroughLayer A j
  let O : Set D := {v | v.val ∈ E}
  let e : O ≃ E := ⟨fun v => ⟨v.val.val, v.prop⟩,
    fun v => ⟨⟨v.val, scaleThree_layer_before_subset A j v.prop⟩, v.prop⟩,
    fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, ?_⟩
  intro u v
  change (_ ≠ _ ∧ (u.val.val ∆ v.val.val).card ≤ 3) ↔
    (u.val ≠ v.val ∧ (u.val.val ∆ v.val.val).card ≤ 3)
  exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))

private theorem scaleThreeLinkLayer_centers_inCore {α : Type*} [LinearOrder α]
    (A : Finset α) {j : α} (hj : j ∉ A) :
    let E := scaleThreeLinkBeforeLayer A j
    let D := scaleThreeLinkThroughLayer A j
    let G := scaleThreeRipsGraph D
    let O : Set D := {v | v.val ∈ E}
    ∀ U : Finset D, U.Nonempty → (∀ v ∈ U, v ∉ O) → starClusterFace G O U →
      ∃ c ∈ O, c.val ⊆ A ∧ G.IsClique (insert c U : Finset D) ∧
        ∀ v ∈ O, G.IsClique (insert v U : Finset D) → v = c ∨ G.Adj c v := by
  intro E D G O U hU hUout hstar
  have hjv (v : D) (hv : v ∈ O) : j ∉ v.val := by
    intro h
    have he : v.val ∈ E := hv
    exact (lt_irrefl _) (he.2 j h hj)
  let P (v : D) := v.val.erase j
  let C := U.image P
  have hC : C.Nonempty := hU.image P
  have hjU (v : D) (hv : v ∈ U) : j ∈ v.val := scaleThree_layer_new_pos v.prop (hUout v hv)
  have heU (v : D) (hv : v ∈ U) : insert j (P v) = v.val := Finset.insert_erase (hjU v hv)
  have hsub (X : Finset α) (hX : X ∈ C) : X ⊆ A := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hX
    exact (scaleThree_layer_erase hj v.prop.1 (hjU v hv)).1
  have hcard (X : Finset α) (hX : X ∈ C) : X.card = 2 ∨ X.card = 1 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hX
    exact (scaleThree_layer_erase hj v.prop.1 (hjU v hv)).2
  obtain ⟨o, ho, hoU⟩ := hstar
  have hclU := hoU.subset (Finset.coe_subset.mpr (Finset.subset_insert o U))
  have hcl (X : Finset α) (hX : X ∈ C) (Y : Finset α) (hY : Y ∈ C) : (X ∆ Y).card ≤ 3 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
    change (x.val.erase j ∆ y.val.erase j).card ≤ 3
    rw [scaleThree_layer_dist_erase (hjU x hx) (hjU y hy)]
    by_cases h : x = y
    · simp [h]
    · exact (hclU hx hy h).2
  have hcommon (v : D) (hv : v ∈ O) (hvU : G.IsClique (insert v U : Finset D)) :
      v.val ∈ scaleThreeLayerCommonNeighbors A j C := by
    refine ⟨v.prop.1, hjv v hv, ?_⟩
    intro X hX
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hX
    rw [heU u hu]
    exact (hvU (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hu)
      (fun h => hUout u hu (h ▸ hv))).2
  obtain ⟨c, hc, hcA, hcv⟩ := scaleThreeLayerCommonNeighbors_exists_center hj hC hsub hcard hcl
    ⟨o.val, hcommon o ho hoU⟩
  have hcE : c ∈ E := ⟨hc.1, fun _ hk hkA => (hkA (hcA hk)).elim⟩
  let w : D := ⟨c, scaleThree_layer_before_subset A j hcE⟩
  have hw : w ∈ O := hcE
  refine ⟨w, hw, hcA, ?_, ?_⟩
  · rw [Finset.coe_insert, G.isClique_insert]
    refine ⟨hclU, ?_⟩
    intro u hu hne
    refine ⟨hne, ?_⟩
    have h := hc.2.2 (P u) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    rw [heU u hu] at h
    exact h
  · intro v hv hvU
    by_cases he : v = w
    · exact Or.inl he
    · exact Or.inr ⟨Ne.symm he, hcv _ (hcommon v hv hvU)⟩

private theorem scaleThreeLinkLayer_centers {α : Type*} [LinearOrder α]
    (A : Finset α) {j : α} (hj : j ∉ A) :
    let E := scaleThreeLinkBeforeLayer A j
    let D := scaleThreeLinkThroughLayer A j
    let G := scaleThreeRipsGraph D
    let O : Set D := {v | v.val ∈ E}
    ∀ U : Finset D, U.Nonempty → (∀ v ∈ U, v ∉ O) → starClusterFace G O U →
      ∃ c ∈ O, G.IsClique (insert c U : Finset D) ∧
        ∀ v ∈ O, G.IsClique (insert v U : Finset D) → v = c ∨ G.Adj c v := by
  intro E D G O U hU hUout hstar
  obtain ⟨c, hc, _, hcl, hadj⟩ := scaleThreeLinkLayer_centers_inCore A hj U hU hUout hstar
  exact ⟨c, hc, hcl, hadj⟩

/-- The old-vertex star cluster of a translated link layer retracts up to
homotopy onto the complex before that layer. -/
theorem scaleThreeLinkLayer_starClusterEquiv {α : Type*} [LinearOrder α] [Fintype α]
    (A : Finset α) {j : α} (hj : j ∉ A) :
    let E := scaleThreeLinkBeforeLayer A j
    let D := scaleThreeLinkThroughLayer A j
    let O : Set D := {v | v.val ∈ E}
    Nonempty (realizationOnFaces (scaleThreeRipsComplex D)
        (starClusterFace (scaleThreeRipsGraph D) O) ≃ₕ
      geometricRealization (scaleThreeRipsComplex E)) := by
  obtain ⟨e⟩ := starClusterRealizationEquiv (scaleThreeLinkLayer_centers A hj)
  exact ⟨e.trans (realizationHomotopyEquivOfIso (cliqueComplexIsoOfGraphIso
    (scaleThreeLinkLayer_graphIso A j)))⟩

/-- Triangle-layer faces seen from a deletion vertex. They either omit a
triangle edge or use only singleton labels from the triangle. -/
theorem scaleThreeTriangleLayer_coreNeighbor_iff {α : Type*} [LinearOrder α]
    {A T : Finset α} {j : α} (hj : j ∉ A) (hTA : T ⊆ A) (hT : T.card = 3)
    {C : Finset (Finset α)}
    (hC : ∀ P ∈ C, P ⊆ A ∧ (P.card = 1 ∨ P ∈ T.powersetCard 2)) :
    (∃ Q ∈ scaleThreeLayerCommonNeighbors A j C, Q ⊆ A) ↔
      (¬ T.powersetCard 2 ⊆ C) ∨ ∀ P ∈ C, P.card = 1 → P ⊆ T := by
  have hbase (Q : Finset α) (hQA : Q ⊆ A) (hQp : Q.Nonempty) (hQ3 : Q.card ≤ 3)
      (h : ∀ P ∈ C, (Q ∆ P).card ≤ 2) : Q ∈ scaleThreeLayerCommonNeighbors A j C := by
    have hjQ : j ∉ Q := fun he => hj (hQA he)
    refine ⟨Or.inl ⟨hQA, hQp, hQ3⟩, hjQ, ?_⟩
    intro P hP
    rw [dist_insert_right _ _ hjQ (fun h => hj ((hC P hP).1 h))]
    have hb := h P hP
    omega
  constructor
  · rintro ⟨Q, hQ, hQA⟩
    by_cases hfull : T.powersetCard 2 ⊆ C
    · right
      have htQ (P : Finset α) (hP : P ∈ C) : (Q ∆ P).card ≤ 2 := by
        have he := hQ.2.2 P hP
        rw [dist_insert_right _ _ hQ.2.1 (fun h => hj ((hC P hP).1 h))] at he
        omega
      have hQsize : Q.Nonempty ∧ Q.card ≤ 3 := by
        rcases hQ.1 with hq | ⟨k, hk, R, hR, he, _⟩
        · exact hq.2
        · exact (hk (hQA (he.symm ▸ Finset.mem_insert_self _ _))).elim
      have hmeet (P : Finset α) (hP : P ∈ T.powersetCard 2) : (Q ∩ P).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_pos.mpr hQsize.1
        have := (Finset.mem_powersetCard.mp hP).2
        have := dist_add_inter Q P
        have := htQ P (hfull hP)
        omega
      have hcap : 2 ≤ (T ∩ Q).card := by
        by_contra! hsmall
        have hd := Finset.card_sdiff_add_card_inter T Q
        obtain ⟨P, hP, hP2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (T \ Q).card by omega)
        have hp : P ∈ T.powersetCard 2 := Finset.mem_powersetCard.mpr
          ⟨hP.trans Finset.sdiff_subset, hP2⟩
        obtain ⟨x, hx⟩ := hmeet P hp
        obtain ⟨hxQ, hxP⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_sdiff.mp (hP hxP)).2 hxQ
      have hQ2 := hcap.trans (Finset.card_le_card (Finset.inter_subset_right : T ∩ Q ⊆ Q))
      have hQT : Q ⊆ T := by
        by_cases h3 : Q.card = 3
        · have hTQ : T ⊆ Q := by
            intro x hx
            have hcard : (T.erase x).card = 2 := by
              rw [Finset.card_erase_of_mem hx, hT]
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (T.erase x).card by omega)
            have hxy : x ≠ y := ((Finset.mem_erase.mp hy).1).symm
            have hP : ({x, y} : Finset α) ∈ T.powersetCard 2 := by
              exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr
                (Finset.mem_of_mem_erase hy)), by simp [hxy]⟩
            have he := dist_add_inter Q ({x, y} : Finset α)
            have hh := htQ _ (hfull hP)
            have hcard2 := (Finset.mem_powersetCard.mp hP).2
            have hsub : Q ∩ ({x, y} : Finset α) = {x, y} := by
              apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              omega
            exact (Finset.mem_inter.mp (hsub.symm ▸ Finset.mem_insert_self _ _)).1
          exact (Finset.eq_of_subset_of_card_le hTQ (by omega)).symm.subset
        · exact (Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : T ∩ Q ⊆ Q)
            (by omega)).symm.subset.trans Finset.inter_subset_left
      intro P hP hP1
      have he := htQ P hP
      have h := dist_add_inter Q P
      have hsub : Q ∩ P = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro x hx
      exact hQT (Finset.mem_inter.mp (hsub.symm ▸ hx)).1
    · exact Or.inl hfull
  · rintro (hmiss | hkeep)
    · obtain ⟨R, hR, hnR⟩ := Finset.not_subset.mp hmiss
      obtain ⟨hRT, hRc⟩ := Finset.mem_powersetCard.mp hR
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (T \ R).card by
        rw [Finset.card_sdiff_of_subset hRT, hT, hRc]; decide)
      obtain ⟨haT, haR⟩ := Finset.mem_sdiff.mp ha
      have hA := hTA haT
      have hQA : ({a} : Finset α) ⊆ A := Finset.singleton_subset_iff.mpr hA
      refine ⟨{a}, hbase _ hQA (Finset.singleton_nonempty _) (by simp) ?_, hQA⟩
      intro P hp
      have hd := dist_add_inter ({a} : Finset α) P
      rw [Finset.card_singleton] at hd
      rcases (hC P hp).2 with hp1 | hp2
      · omega
      · obtain ⟨hpT, hpc⟩ := Finset.mem_powersetCard.mp hp2
        have hmem : a ∈ P := by
          by_contra hn
          have he : T \ R = {a} := (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr ha) (by rw [Finset.card_sdiff_of_subset hRT, Finset.card_singleton]; omega)).symm
          have hPR : P ⊆ R := by
            intro x hx
            by_contra hxr
            have hxT : x ∈ T \ R := Finset.mem_sdiff.mpr ⟨hpT hx, hxr⟩
            rw [he, Finset.mem_singleton] at hxT
            exact hn (hxT ▸ hx)
          exact hnR ((Finset.eq_of_subset_of_card_le hPR (by omega)) ▸ hp)
        have := Finset.card_pos.mpr (show (({a} : Finset α) ∩ P).Nonempty from
          ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hmem⟩⟩)
        omega
    · refine ⟨T, hbase _ hTA (Finset.card_pos.mp (by omega)) hT.le ?_, hTA⟩
      intro P hp
      rcases (hC P hp).2 with hp1 | hp2
      · rw [symmDiff, Finset.sdiff_eq_empty_iff_subset.mpr (hkeep P hp hp1), Finset.union_empty,
          Finset.card_sdiff_of_subset (hkeep P hp hp1), hT, hp1]
      · obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp2
        rw [symmDiff, Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.union_empty,
          Finset.card_sdiff_of_subset hs, hT, hc]
        decide


private theorem pair_eq_of_mem {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (hc : S.card = 2) (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) : S = {x, y} :=
  (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by simp [hc, hxy])).symm

/-- A nonempty intersecting family of pairs is supported at a common vertex
or on three vertices. -/
private theorem scaleThree_pairFamily_star_or_triangle {α : Type*} [DecidableEq α]
    {A : Finset α} {C : Finset (Finset α)} (hne : C.Nonempty)
    (hc : ∀ P ∈ C, P ⊆ A ∧ P.card = 2)
    (hcl : ∀ P ∈ C, ∀ Q ∈ C, (P ∩ Q).Nonempty) :
    (∃ a ∈ A, ∀ P ∈ C, a ∈ P) ∨ ∃ T ⊆ A, T.card = 3 ∧ ∀ P ∈ C, P ⊆ T := by
  by_cases hstar : ∃ a ∈ A, ∀ P ∈ C, a ∈ P
  · exact Or.inl hstar
  · right
    push Not at hstar
    obtain ⟨P₀, hP₀⟩ := hne
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hc P₀ hP₀).2
    have ha : a ∈ A := (hc _ hP₀).1 (Finset.mem_insert_self _ _)
    have hb : b ∈ A := (hc _ hP₀).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨P₁, hP₁, ha₁⟩ := hstar a ha
    obtain ⟨P₂, hP₂, hb₂⟩ := hstar b hb
    obtain ⟨c, hcm⟩ := hcl P₁ hP₁ P₂ hP₂
    obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hcm
    have hcA : c ∈ A := (hc P₁ hP₁).1 hc1
    have hac : a ≠ c := fun he => ha₁ (he ▸ hc1)
    have hbc : b ≠ c := fun he => hb₂ (he ▸ hc2)
    have hb₁ : b ∈ P₁ := by
      obtain ⟨x, hx⟩ := hcl _ hP₀ P₁ hP₁
      obtain ⟨hx0, hx1⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
      exact (hx0.resolve_left (fun h => ha₁ (h ▸ hx1))) ▸ hx1
    have ha₂ : a ∈ P₂ := by
      obtain ⟨x, hx⟩ := hcl _ hP₀ P₂ hP₂
      obtain ⟨hx0, hx2⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
      exact (hx0.resolve_right (fun h => hb₂ (h ▸ hx2))) ▸ hx2
    have he1 := pair_eq_of_mem (hc P₁ hP₁).2 hbc hb₁ hc1
    have he2 := pair_eq_of_mem (hc P₂ hP₂).2 hac ha₂ hc2
    refine ⟨{a, b, c}, Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hcA)),
      by simp [hab, hac, hbc], ?_⟩
    intro P hP x hx
    by_contra hn
    obtain ⟨y, hy⟩ := hcl _ hP₀ P hP
    obtain ⟨hy0, hyP⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy0
    have hxy : x ≠ y := fun he => hn (by rw [he]; rcases hy0 with rfl | rfl <;> simp)
    have hPxy := pair_eq_of_mem (hc P hP).2 hxy hx hyP
    rcases hy0 with rfl | rfl
    · have h := hcl P₁ hP₁ P hP
      rw [he1, hPxy] at h
      obtain ⟨z, hz⟩ := h
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact hn (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · exact hz.1.elim hab hac
    · have h := hcl P₂ hP₂ P hP
      rw [he2, hPxy] at h
      obtain ⟨z, hz⟩ := h
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.2 with rfl | rfl
      · exact hn (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · exact hz.1.elim (Ne.symm hab) hbc


/-- Layers whose outside index exceeds all indices of the apex lie entirely
in the old-vertex star cluster. They preserve the homotopy type of the link. -/
theorem scaleThreeLinkAfterMaxLayer_equiv {α : Type*} [LinearOrder α] [Fintype α]
    (A : Finset α) (j : α) (hmax : ∀ a ∈ A, a < j) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) ≃ₕ
      geometricRealization (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))) := by
  let E := scaleThreeLinkBeforeLayer A j
  let D := scaleThreeLinkThroughLayer A j
  let G := scaleThreeRipsGraph D
  let O : Set D := {v | v.val ∈ E}
  have hj : j ∉ A := fun h => (lt_irrefl _) (hmax j h)
  obtain ⟨e⟩ := scaleThreeLinkLayer_starClusterEquiv A hj
  have hStar (S : Finset D) (hS : S ∈ cliqueComplex G) : starClusterFace G O S := by
    by_cases h : ∃ v ∈ S, v ∈ O
    · obtain ⟨v, hv, ho⟩ := h
      exact ⟨v, ho, by simpa only [Finset.insert_eq_of_mem hv] using hS.2⟩
    push Not at h
    let P (v : D) : Finset α := v.val.erase j
    let C := S.image P
    have hjU (v : D) (hv : v ∈ S) : j ∈ v.val := scaleThree_layer_new_pos v.prop (h v hv)
    have heU (v : D) (hv : v ∈ S) : insert j (P v) = v.val := Finset.insert_erase (hjU v hv)
    have hcard (X : Finset α) (hX : X ∈ C) : X ⊆ A ∧ X.card = 2 := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hX
      have hd : v.val ∈ scaleThreeTranslatedLink A := v.prop.1
      obtain ⟨hsub, hsize⟩ := scaleThree_layer_erase hj hd (hjU v hv)
      refine ⟨hsub, ?_⟩
      rcases hd with hal | ⟨k, hk, R, hR, he, ho⟩
      · exact (hj (hal.1 (hjU v hv))).elim
      · have hk' : j = k := (Finset.mem_insert.mp (he ▸ hjU v hv)).resolve_right (fun hr => hj (hR hr))
        subst k
        change (v.val.erase j).card = 2
        rw [he, Finset.erase_insert (fun hr => hj (hR hr))]
        exact ho.resolve_right (fun ⟨i, hi, hji, _⟩ => (hji.asymm (hmax i hi)).elim)
    have hcl (X : Finset α) (hX : X ∈ C) (Y : Finset α) (hY : Y ∈ C) : (X ∩ Y).Nonempty := by
      have hx := (hcard X hX).2
      have hy := (hcard Y hY).2
      have hd := dist_add_inter X Y
      have hdist : (X ∆ Y).card ≤ 3 := by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hY
        change (v.val.erase j ∆ w.val.erase j).card ≤ 3
        rw [scaleThree_layer_dist_erase (hjU v hv) (hjU w hw)]
        by_cases he : v = w
        · simp [he]
        · exact (hS.2 hv hw he).2
      exact Finset.card_pos.mp (by omega)
    suffices ∃ Q : Finset α, Q ⊆ A ∧ Q.Nonempty ∧ Q.card ≤ 3 ∧ ∀ X ∈ C, (Q ∆ X).card ≤ 2 by
      obtain ⟨Q, hQA, hQ, hQ3, hd⟩ := this
      have hQE : Q ∈ E := ⟨Or.inl ⟨hQA, hQ, hQ3⟩, fun k hk ha => (ha (hQA hk)).elim⟩
      let q : D := ⟨Q, scaleThree_layer_before_subset A j hQE⟩
      refine ⟨q, hQE, ?_⟩
      rw [Finset.coe_insert, G.isClique_insert]
      refine ⟨hS.2, ?_⟩
      intro v hv hne
      refine ⟨hne, ?_⟩
      change (Q ∆ v.val).card ≤ 3
      rw [← heU v hv]
      have hp : P v ∈ C := Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have hd' := hd _ hp
      have hf := (hcard _ hp).1
      rw [dist_insert_right _ _ (fun h => hj (hQA h)) (fun h => hj (hf h))]
      omega
    rcases scaleThree_pairFamily_star_or_triangle (hS.1.image P) hcard hcl with
      ⟨a, ha, hp⟩ | ⟨T, hTA, hT, hs⟩
    · refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty _, by simp, ?_⟩
      intro X hX
      have he := dist_add_inter ({a} : Finset α) X
      rw [Finset.card_singleton] at he
      have hX2 := (hcard X hX).2
      have hcap : 0 < (({a} : Finset α) ∩ X).card := Finset.card_pos.mpr
        ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hp X hX⟩⟩
      omega
    · refine ⟨T, hTA, Finset.card_pos.mp (by omega), hT.le, ?_⟩
      intro X hX
      rw [symmDiff, Finset.sdiff_eq_empty_iff_subset.mpr (hs X hX), Finset.union_empty,
        Finset.card_sdiff_of_subset (hs X hX), hT, (hcard X hX).2]
      decide
  let f : geometricRealization (cliqueComplex G) ≃ₜ realizationOnFaces (cliqueComplex G) (starClusterFace G O) :=
    { toFun := fun x => ⟨x, hStar _ x.prop⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact ⟨f.toHomotopyEquiv.trans e⟩


private def fourCore : Set (Finset (Fin 4)) := {F | F.Nonempty ∧ F.card ≤ 3}
private def fourCoreReps : Finset (Finset (Fin 4)) := fourCubeMarker.erase ∅

private theorem fourCoreReps_card : fourCoreReps.card = 7 := by decide +kernel

private theorem mem_fourCore_iff (p : Finset (Fin 4)) (b : Bool) (hp : p ∈ fourCubeMarker) :
    (if b then p else univ \ p) ∈ fourCore ↔ p ∈ fourCoreReps := by
  change ((if b then p else univ \ p).Nonempty ∧ (if b then p else univ \ p).card ≤ 3) ↔ _
  revert p b
  decide +kernel

private noncomputable def fourCoreGraphIso : crossPolytopeGraph 6 ≃g scaleThreeRipsGraph fourCore := by
  let E : Fin 7 ≃ fourCoreReps := (Fintype.equivFinOfCardEq (by simp [fourCoreReps_card])).symm
  let emb (p : fourCoreReps × Bool) : fourCubeMarker × Bool :=
    (⟨p.1.val, Finset.mem_of_mem_erase p.1.prop⟩, p.2)
  let f (p : fourCoreReps × Bool) : fourCore :=
    ⟨fourCubeOppositePairEquiv (emb p), (mem_fourCore_iff _ _ (emb p).1.prop).mpr p.1.prop⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      have he' := fourCubeOppositePairEquiv.injective (congrArg Subtype.val he)
      exact Prod.ext (Subtype.ext (congrArg (fun x : fourCubeMarker × Bool => x.1.val) he'))
        (congrArg (fun x : fourCubeMarker × Bool => x.2) he')
    · intro F
      obtain ⟨⟨p, b⟩, he⟩ := fourCubeOppositePairEquiv.surjective F.val
      have hp : p.val ∈ fourCoreReps := (mem_fourCore_iff _ _ p.prop).mp (he.symm ▸ F.prop)
      exact ⟨(⟨p.val, hp⟩, b), Subtype.ext he⟩
  let iso := (Equiv.prodCongr E (Equiv.refl Bool)).trans (Equiv.ofBijective f hf)
  refine ⟨iso, ?_⟩
  rintro ⟨i, b⟩ ⟨j, c⟩
  change iso (i,b) ≠ iso (j,c) ∧ ((iso (i,b)).val ∆ (iso (j,c)).val).card ≤ 3 ↔ i ≠ j
  rw [fourCube_symmDiff_card_le_three]
  have ho : ∀ i b, univ \ (iso (i,b)).val = (iso (i,!b)).val := by
    intro i b
    cases b <;> simp [iso, f, emb, fourCubeOppositePairEquiv]
  rw [ho]
  constructor
  · rintro ⟨hd, hn⟩ he
    subst j
    cases b <;> cases c <;> simp_all
  · intro hn
    exact ⟨fun h => hn (congrArg Prod.fst (iso.injective h)),
      fun h => hn (congrArg Prod.fst (iso.injective (Subtype.ext h))).symm⟩

private noncomputable def scaleThreeFourCoreGraphIso {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : A.card = 4) :
    crossPolytopeGraph 6 ≃g scaleThreeRipsGraph {F : Finset α | F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3} := by
  let e := (A.equivFinOfCardEq hA).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have he : (univ : Finset (Fin 4)).map e = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact ((A.equivFinOfCardEq hA).symm i).prop
    · intro hx
      exact Finset.mem_map.mpr ⟨(A.equivFinOfCardEq hA) ⟨x, hx⟩, Finset.mem_univ _,
        congrArg Subtype.val ((A.equivFinOfCardEq hA).symm_apply_apply ⟨x, hx⟩)⟩
  let T : Set (Finset α) := {F | F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3}
  let f (P : fourCore) : T := ⟨P.val.map e, he ▸ Finset.map_subset_map.mpr (Finset.subset_univ _),
    P.prop.1.map (f := e), by simpa only [Finset.card_map] using P.prop.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro P Q h
      exact Subtype.ext (Finset.map_injective e (congrArg Subtype.val h))
    · intro P
      have hP : P.val ⊆ (univ : Finset (Fin 4)).map e := he.symm ▸ P.prop.1
      obtain ⟨Q, _, hQ⟩ := Finset.subset_map_iff.mp hP
      have hne : Q.Nonempty := Finset.map_nonempty.mp (hQ.symm ▸ P.prop.2.1)
      have hc : Q.card ≤ 3 := by rw [← Finset.card_map (f := e), ← hQ]; exact P.prop.2.2
      exact ⟨⟨Q, hne, hc⟩, Subtype.ext hQ.symm⟩
  let g : scaleThreeRipsGraph fourCore ≃g scaleThreeRipsGraph T := by
    refine ⟨Equiv.ofBijective f hf, ?_⟩
    intro P Q
    change f P ≠ f Q ∧ (P.val.map e ∆ Q.val.map e).card ≤ 3 ↔ P ≠ Q ∧ (P.val ∆ Q.val).card ≤ 3
    rw [← Finset.card_map (f := e) (s := P.val ∆ Q.val)]
    simp [symmDiff, Finset.map_union, Finset.map_sdiff, hf.injective.ne_iff]
  exact fourCoreGraphIso.trans g

/-- The deletion part of the link of a four-element set is a six-sphere. -/
noncomputable def scaleThreeFourCoreHomeomorph {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : A.card = 4) : geometricRealization (scaleThreeRipsComplex
      {F : Finset α | F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3}) ≃ₜ EuclideanSphereModel 6 := by
  exact (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
    (scaleThreeFourCoreGraphIso A hA))).symm.trans (crossPolytopeSphereHomeomorph 6)


/-- The first set of size four in the full-cube filtration. -/
def scaleThreeFirstFourSet {n : ℕ} (hn : 4 ≤ n) : Finset (Fin n) :=
  (univ : Finset (Fin 4)).map (Fin.castLEEmb hn)

@[simp] theorem scaleThreeFirstFourSet_card {n : ℕ} (hn : 4 ≤ n) :
    (scaleThreeFirstFourSet hn).card = 4 := by simp [scaleThreeFirstFourSet]

@[simp] theorem mem_scaleThreeFirstFourSet {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    i ∈ scaleThreeFirstFourSet hn ↔ i.val < 4 := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h
    exact x.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

@[simp] theorem scaleThreeEarlierFamily_firstFourSet {n : ℕ} (hn : 4 ≤ n) :
    scaleThreeEarlierFamily (scaleThreeFirstFourSet hn) = {B : Finset (Fin n) | B.card ≤ 3} := by
  let A := scaleThreeFirstFourSet hn
  ext B
  change scaleThreeFiltrationKey B < scaleThreeFiltrationKey A ↔ B.card ≤ 3
  rw [scaleThreeFiltrationKey, scaleThreeFiltrationKey, Prod.Lex.toLex_lt_toLex,
    scaleThreeFirstFourSet_card]
  constructor
  · rintro (hc | ⟨hc, h⟩)
    · omega
    change toColex (show Finset (Fin n)ᵒᵈ from A) < toColex (show Finset (Fin n)ᵒᵈ from B) at h
    obtain ⟨x, hxB, hxA, hx⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp h
    have hb : (x : Fin n).val ≥ 4 := Nat.le_of_not_gt (fun he => hxA ((mem_scaleThreeFirstFourSet hn _).mpr he))
    have hbA : ¬ B ⊆ A := fun h => hxA (h hxB)
    have haB : ¬ A ⊆ B := by
      intro hAB
      change B.card = 4 at hc
      have he := Finset.eq_of_subset_of_card_le hAB (hc.trans (scaleThreeFirstFourSet_card hn).symm).le
      exact hbA he.ge
    obtain ⟨y, hyA, hyB⟩ := Finset.not_subset.mp haB
    have hy : (y : Fin n).val < 4 := (mem_scaleThreeFirstFourSet hn _).mp hyA
    have hxy := hx y hyA hyB
    change (x : Fin n).val < (y : Fin n).val at hxy
    exact (by omega : False).elim
  · exact fun h => Or.inl (by omega)

private def scaleThreeLinkCutoff {n : ℕ} (A : Finset (Fin n)) (k : ℕ) : Set (Finset (Fin n)) :=
  {F | F ∈ scaleThreeTranslatedLink A ∧ ∀ j ∈ F, j ∉ A → j.val < k}

private theorem scaleThreeLinkCutoff_firstFour_base {n : ℕ} (hn : 4 ≤ n) :
    scaleThreeLinkCutoff (scaleThreeFirstFourSet hn) 4 =
      {F | F ⊆ scaleThreeFirstFourSet hn ∧ F.Nonempty ∧ F.card ≤ 3} := by
  ext F
  change (F ∈ scaleThreeTranslatedLink (scaleThreeFirstFourSet hn) ∧ _) ↔ _
  constructor
  · rintro ⟨h, hlt⟩
    rcases h with h | ⟨j, hj, P, _, rfl, _⟩
    · exact h
    · exact (hj ((mem_scaleThreeFirstFourSet hn j).mpr (hlt j (Finset.mem_insert_self _ _) hj))).elim
  · intro h
    exact ⟨Or.inl h, fun j hj hnot => (hnot (h.1 hj)).elim⟩

/-- All translated link layers at the first four-set retract to its
four-coordinate deletion shell. -/
theorem scaleThreeFirstFourSet_link_equiv_core {n : ℕ} (hn : 4 ≤ n) :
    let A := scaleThreeFirstFourSet hn
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeTranslatedLink A)) ≃ₕ
      geometricRealization (scaleThreeRipsComplex {F | F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3})) := by
  let A := scaleThreeFirstFourSet hn
  have hCut (k : ℕ) (hk : 4 ≤ k) : k ≤ n → Nonempty
      (geometricRealization (scaleThreeRipsComplex (scaleThreeLinkCutoff A k)) ≃ₕ
        geometricRealization (scaleThreeRipsComplex {F | F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3})) := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [scaleThreeLinkCutoff_firstFour_base hn]
      exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    | succ k hk ih =>
      intro hkn
      let j : Fin n := ⟨k, by omega⟩
      have hmax : ∀ a ∈ A, a < j := by
        intro a ha
        exact Nat.lt_of_lt_of_le ((mem_scaleThreeFirstFourSet hn a).mp ha) hk
      have hb : scaleThreeLinkBeforeLayer A j = scaleThreeLinkCutoff A k := rfl
      have ht : scaleThreeLinkThroughLayer A j = scaleThreeLinkCutoff A (k+1) := by
        ext F
        change (F ∈ scaleThreeTranslatedLink A ∧ ∀ b ∈ F, b ∉ A → b.val ≤ k) ↔
          (F ∈ scaleThreeTranslatedLink A ∧ ∀ b ∈ F, b ∉ A → b.val < k + 1)
        simp
      obtain ⟨e⟩ := scaleThreeLinkAfterMaxLayer_equiv A j hmax
      rw [hb, ht] at e
      exact (ih (by omega)).map e.trans
  have ht : scaleThreeLinkCutoff A n = scaleThreeTranslatedLink A := by
    ext F
    exact ⟨And.left, fun h => ⟨h, fun j _ _ => j.isLt⟩⟩
  change Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeTranslatedLink A)) ≃ₕ
    geometricRealization (scaleThreeRipsComplex {F | F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3}))
  rw [← ht]
  exact hCut n hn le_rfl

/-- Deleting the newly inserted apex recovers the preceding family. -/
def scaleThreePrefixDeletionIso {α : Type*} [LinearOrder α] (A : Finset α) :
    AbstractComplexIso (vertexDeletion (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A))
      (scaleThreeRipsComplex (scaleThreeEarlierFamily A)) := by
  let e : {v : scaleThreePrefix A // v ≠ scaleThreePrefixApex A} ≃ scaleThreeEarlierFamily A :=
    { toFun := fun v => ⟨v.val.val, lt_of_le_of_ne v.val.prop (fun he =>
        v.prop (Subtype.ext (scaleThreeFiltrationKey_injective he)))⟩
      invFun := fun v => by
        have hv : scaleThreeFiltrationKey v.val < scaleThreeFiltrationKey A := v.prop
        let w : scaleThreePrefix A := ⟨v.val, hv.le⟩
        refine ⟨w, ?_⟩
        intro he
        have he' : v.val = A := congrArg Subtype.val he
        rw [he'] at hv
        exact (lt_irrefl _) hv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let G := scaleThreeRipsGraph (scaleThreePrefix A)
  have he : vertexDeletion (cliqueComplex G) (scaleThreePrefixApex A) =
      cliqueComplex (G.induce {v | v ≠ scaleThreePrefixApex A}) := by
    ext S
    change S.image Subtype.val ∈ cliqueComplex G ↔
      S ∈ cliqueComplex (G.induce {v | v ≠ scaleThreePrefixApex A})
    simp [mem_cliqueComplex_iff, Finset.coe_image, isClique_induce_iff]
  rw [scaleThreeRipsComplex, he, scaleThreeRipsComplex]
  refine cliqueComplexIsoOfGraphIso ⟨e, ?_⟩
  intro x y
  change e x ≠ e y ∧ (x.val.val ∆ y.val.val).card ≤ 3 ↔
    x.val ≠ y.val ∧ (x.val.val ∆ y.val.val).card ≤ 3
  exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))

/-- In every ambient dimension with at least four coordinates, the first
four-set stage has the homotopy type of the seven-sphere. -/
theorem scaleThreeRips_firstFourSet_sevenSphere {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix (scaleThreeFirstFourSet hn))) ≃ₕ
      EuclideanSphereModel 7) := by
  let A := scaleThreeFirstFourSet hn
  let K := scaleThreeRipsComplex (scaleThreePrefix A)
  let a := scaleThreePrefixApex A
  let L := geometricRealization (vertexLink K a)
  let X := geometricRealization (vertexDeletion K a)
  obtain ⟨eCore⟩ := scaleThreeFirstFourSet_link_equiv_core hn
  let eL : L ≃ₕ EuclideanSphereModel 6 :=
    (realizationHomotopyEquivOfIso (scaleThreePrefixLinkIso A)).trans (eCore.trans
      (scaleThreeFourCoreHomeomorph A (scaleThreeFirstFourSet_card hn)).toHomotopyEquiv)
  have eDel : X ≃ₕ geometricRealization (scaleThreeRipsComplex {F : Finset (Fin n) | F.card ≤ 3}) := by
    have e := realizationHomotopyEquivOfIso (scaleThreePrefixDeletionIso A)
    change X ≃ₕ geometricRealization (scaleThreeRipsComplex (scaleThreeEarlierFamily
      (scaleThreeFirstFourSet hn))) at e
    rw [scaleThreeEarlierFamily_firstFourSet] at e
    exact e
  let : ContractibleSpace (geometricRealization (scaleThreeRipsComplex {F : Finset (Fin n) | F.card ≤ 3})) :=
    scaleThreeRips_cardAtMostThree_contractible
  obtain ⟨eUnit⟩ := ContractibleSpace.hequiv_unit
    (geometricRealization (scaleThreeRipsComplex {F : Finset (Fin n) | F.card ≤ 3}))
  let eX := eDel.trans eUnit
  let f := vertexLinkInclusion K a
  have hf : eX.toFun.comp f = ContinuousMap.const L () := by
    ext x
  let H : Homotopy (eX.toFun.comp f) (ContinuousMap.const L ()) :=
    hf.symm ▸ ContinuousMap.Homotopy.refl _
  let eCone := mappingConeTargetNullHomotopyEquiv f eX () H
  exact ⟨(deletionLinkMappingConeHomeomorph K a).symm.toHomotopyEquiv.trans
    (eCone.trans ((pointedWedgeUnitHomeomorph (coneSuspensionSouth L)).toHomotopyEquiv.trans
      ((coneSuspensionHomotopyEquiv eL).trans (euclideanSphereSuspensionHomeomorph 6).toHomotopyEquiv)))⟩


/-- The deletion sets labeling a face in one outside-coordinate layer. -/
def scaleThreeLinkLayerLabels {α : Type*} [LinearOrder α] (A : Finset α) (j : α)
    (S : Finset (scaleThreeLinkThroughLayer A j)) : Finset (Finset α) :=
  S.image fun v => v.val.erase j

private theorem scaleThree_layer_labels_data {α : Type*} [LinearOrder α] {A : Finset α}
    {j : α} (hj : j ∉ A) {S : Finset (scaleThreeLinkThroughLayer A j)}
    (hS : S ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
    (hout : ∀ v ∈ S, v.val ∉ scaleThreeLinkBeforeLayer A j) :
    let C := scaleThreeLinkLayerLabels A j S
    C.Nonempty ∧ (∀ P ∈ C, P ⊆ A ∧ (P.card = 2 ∨ P.card = 1)) ∧
      ∀ P ∈ C, ∀ Q ∈ C, (P ∆ Q).card ≤ 3 := by
  let C := scaleThreeLinkLayerLabels A j S
  have jmem (v : scaleThreeLinkThroughLayer A j) (hv : v ∈ S) : j ∈ v.val :=
    scaleThree_layer_new_pos v.prop (hout v hv)
  refine ⟨hS.1.image _, ?_, ?_⟩
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
    exact scaleThree_layer_erase hj v.prop.1 (jmem v hv)
  · intro P hP Q hQ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hQ
    rw [scaleThree_layer_dist_erase (jmem v hv) (jmem w hw)]
    by_cases he : v = w
    · simp [he]
    · exact (hS.2 hv hw he).2

/-- On a face entirely within a new layer, membership in the old-vertex
star cluster is equivalent to having a deletion vertex as a common neighbor. -/
theorem scaleThreeLinkLayer_starCluster_iff_coreNeighbor {α : Type*} [LinearOrder α]
    {A : Finset α} {j : α} (hj : j ∉ A) {S : Finset (scaleThreeLinkThroughLayer A j)}
    (hS : S ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
    (hout : ∀ v ∈ S, v.val ∉ scaleThreeLinkBeforeLayer A j) :
    starClusterFace (scaleThreeRipsGraph (scaleThreeLinkThroughLayer A j))
      {v | v.val ∈ scaleThreeLinkBeforeLayer A j} S ↔
    ∃ Q ∈ scaleThreeLayerCommonNeighbors A j (scaleThreeLinkLayerLabels A j S), Q ⊆ A := by
  obtain ⟨hne, hdata, hcl⟩ := scaleThree_layer_labels_data hj hS hout
  let D := scaleThreeLinkThroughLayer A j
  let E := scaleThreeLinkBeforeLayer A j
  let G := scaleThreeRipsGraph D
  let C := scaleThreeLinkLayerLabels A j S
  have hlabel (v : D) (hv : v ∈ S) : insert j (v.val.erase j) = v.val :=
    Finset.insert_erase (scaleThree_layer_new_pos v.prop (hout v hv))
  constructor
  · rintro ⟨v, hv, hc⟩
    have hvE : v.val ∈ E := hv
    have hvj : j ∉ v.val := fun h => (lt_irrefl _) (hvE.2 j h hj)
    have hvC : v.val ∈ scaleThreeLayerCommonNeighbors A j C := by
      refine ⟨hvE.1, hvj, ?_⟩
      intro P hP
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
      rw [hlabel w hw]
      exact (hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hw)
        (fun h => hout w hw (h ▸ hvE))).2
    obtain ⟨Q, hQ, hQA, _⟩ := scaleThreeLayerCommonNeighbors_exists_center hj hne
      (fun P hP => (hdata P hP).1) (fun P hP => (hdata P hP).2) hcl ⟨_, hvC⟩
    exact ⟨Q, hQ, hQA⟩
  · rintro ⟨Q, hQ, hQA⟩
    have hQE : Q ∈ E := ⟨hQ.1, fun k hk hkA => (hkA (hQA hk)).elim⟩
    let q : D := ⟨Q, scaleThree_layer_before_subset A j hQE⟩
    refine ⟨q, hQE, ?_⟩
    rw [Finset.coe_insert, G.isClique_insert]
    refine ⟨hS.2, fun v hv hne => ⟨hne, ?_⟩⟩
    have hp : v.val.erase j ∈ C := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hh := hQ.2.2 _ hp
    rw [hlabel v hv] at hh
    exact hh

private theorem scaleThree_layer_coreNeighbor_of_star {α : Type*} [LinearOrder α]
    {A : Finset α} {j a : α} (hj : j ∉ A) (ha : a ∈ A) {C : Finset (Finset α)}
    (hC : ∀ P ∈ C, P ⊆ A ∧ (P.card = 2 ∨ P.card = 1))
    (hcenter : ∀ P ∈ C, P.card = 2 → a ∈ P) :
    ({a} : Finset α) ∈ scaleThreeLayerCommonNeighbors A j C := by
  have hqa := Finset.singleton_subset_iff.mpr ha
  have hqj : j ∉ ({a} : Finset α) := fun h => hj (hqa h)
  refine ⟨Or.inl ⟨hqa, Finset.singleton_nonempty _, by simp⟩, hqj, ?_⟩
  intro P hp
  rw [dist_insert_right _ _ hqj (fun h => hj ((hC P hp).1 h))]
  have he := dist_add_inter ({a} : Finset α) P
  rw [Finset.card_singleton] at he
  rcases (hC P hp).2 with hP | hP
  · have hc : 0 < (({a} : Finset α) ∩ P).card := Finset.card_pos.mpr
      ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hcenter P hp hP⟩⟩
    omega
  · omega

/-- Faces outside the old-vertex star cluster contain all three pairs of a
triangle and a singleton from outside that triangle. -/
theorem scaleThreeLinkLayer_outsideStar_iff_triangle {α : Type*} [LinearOrder α]
    {A : Finset α} {j : α} (hj : j ∉ A) {S : Finset (scaleThreeLinkThroughLayer A j)}
    (hS : S ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
    (hout : ∀ v ∈ S, v.val ∉ scaleThreeLinkBeforeLayer A j) :
    let C := scaleThreeLinkLayerLabels A j S
    ¬ starClusterFace (scaleThreeRipsGraph (scaleThreeLinkThroughLayer A j))
      {v | v.val ∈ scaleThreeLinkBeforeLayer A j} S ↔
    ∃ T ⊆ A, T.card = 3 ∧ C.filter (fun P => P.card = 2) = T.powersetCard 2 ∧
      ∃ P ∈ C, P.card = 1 ∧ ¬ P ⊆ T := by
  let C := scaleThreeLinkLayerLabels A j S
  let E := C.filter fun P => P.card = 2
  obtain ⟨hne, hdata, hcl⟩ := scaleThree_layer_labels_data hj hS hout
  rw [scaleThreeLinkLayer_starCluster_iff_coreNeighbor hj hS hout]
  constructor
  · intro hnone
    have hnostar : ¬ ∃ a ∈ A, ∀ P ∈ C, P.card = 2 → a ∈ P := by
      rintro ⟨a, ha, hc⟩
      exact hnone ⟨{a}, scaleThree_layer_coreNeighbor_of_star hj ha hdata hc,
        Finset.singleton_subset_iff.mpr ha⟩
    have hEn : E.Nonempty := by
      by_contra hn
      obtain ⟨P, hp⟩ := hne
      have hp1 := (hdata P hp).2.resolve_left (fun h => hn ⟨P, Finset.mem_filter.mpr ⟨hp, h⟩⟩)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hp1
      refine hnostar ⟨a, (hdata _ hp).1 (Finset.mem_singleton_self _), fun Q hQ hQ2 => ?_⟩
      exact (hn ⟨Q, Finset.mem_filter.mpr ⟨hQ, hQ2⟩⟩).elim
    have hE (P : Finset α) (hP : P ∈ E) : P ⊆ A ∧ P.card = 2 :=
      ⟨(hdata P (Finset.mem_filter.mp hP).1).1, (Finset.mem_filter.mp hP).2⟩
    have hm (P : Finset α) (hp : P ∈ E) (Q : Finset α) (hq : Q ∈ E) : (P ∩ Q).Nonempty := by
      apply Finset.card_pos.mp
      have h := dist_add_inter P Q
      have := (hE P hp).2
      have := (hE Q hq).2
      have := hcl P (Finset.mem_filter.mp hp).1 Q (Finset.mem_filter.mp hq).1
      omega
    obtain hstar | ⟨T, hTA, hT, hs⟩ := scaleThree_pairFamily_star_or_triangle hEn hE hm
    · exact (hnostar ⟨_, hstar.choose_spec.1,
        fun P hP hP2 => hstar.choose_spec.2 P (Finset.mem_filter.mpr ⟨hP, hP2⟩)⟩).elim
    · have hCt (P : Finset α) (hP : P ∈ C) : P ⊆ A ∧ (P.card = 1 ∨ P ∈ T.powersetCard 2) := by
        refine ⟨(hdata P hP).1, ?_⟩
        rcases (hdata P hP).2 with hP2 | hP1
        · exact Or.inr (Finset.mem_powersetCard.mpr ⟨hs P (Finset.mem_filter.mpr ⟨hP, hP2⟩), hP2⟩)
        · exact Or.inl hP1
      have hnone' : ¬ ((¬ T.powersetCard 2 ⊆ C) ∨ ∀ P ∈ C, P.card = 1 → P ⊆ T) :=
        fun h => hnone ((scaleThreeTriangleLayer_coreNeighbor_iff hj hTA hT hCt).mpr h)
      push Not at hnone'
      obtain ⟨hall, hsing⟩ := hnone'
      have heq : E = T.powersetCard 2 := by
        apply Finset.Subset.antisymm
        · exact fun P hP => Finset.mem_powersetCard.mpr ⟨hs P hP, (hE P hP).2⟩
        · exact fun _ hP => Finset.mem_filter.mpr ⟨hall hP, (Finset.mem_powersetCard.mp hP).2⟩
      exact ⟨T, hTA, hT, heq, hsing⟩
  · rintro ⟨T, hTA, hT, heq, P, hP, hP1, hPT⟩ h
    have hCt (Q : Finset α) (hQ : Q ∈ C) : Q ⊆ A ∧ (Q.card = 1 ∨ Q ∈ T.powersetCard 2) := by
      refine ⟨(hdata Q hQ).1, ?_⟩
      rcases (hdata Q hQ).2 with hQ2 | hQ1
      · exact Or.inr (heq ▸ Finset.mem_filter.mpr ⟨hQ, hQ2⟩)
      · exact Or.inl hQ1
    rcases (scaleThreeTriangleLayer_coreNeighbor_iff hj hTA hT hCt).mp h with hmiss | hkeep
    · exact hmiss (fun Q hQ => (Finset.mem_filter.mp (heq.symm ▸ hQ)).1)
    · exact hPT (hkeep P hP hP1)


noncomputable section

variable {α : Type*} [LinearOrder α] [Fintype α] {A : Finset α} {j : α}

private abbrev LayerVertices (A : Finset α) (j : α) := ↥(scaleThreeLinkThroughLayer A j)
private abbrev LayerTriangle (A : Finset α) := {T : Finset α // T ⊆ A ∧ T.card = 3}
private abbrev LayerUpper (A : Finset α) (j : α) := ↥(A.filter (j < ·))

private def layerVertex (hj : j ∉ A) (P : Finset α)
    (hP : P ⊆ A ∧ (P.card = 2 ∨ ∃ a ∈ A, j < a ∧ P = {a})) : LayerVertices A j :=
  ⟨insert j P, ⟨Or.inr ⟨j, hj, P, hP.1, rfl, hP.2⟩,
    fun _ hv h => ((Finset.mem_insert.mp hv).resolve_right (fun he => h (hP.1 he))).le⟩⟩

omit [Fintype α] in
@[simp] private theorem layerVertex_label (hj : j ∉ A) (P : Finset α)
    (hP : P ⊆ A ∧ (P.card = 2 ∨ ∃ a ∈ A, j < a ∧ P = {a})) :
    (layerVertex hj P hP).val.erase j = P := Finset.erase_insert (fun h => hj (hP.1 h))

private def layerUpperVertex (hj : j ∉ A) (a : LayerUpper A j) : LayerVertices A j :=
  layerVertex hj {a.val} ⟨Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp a.prop).1,
    Or.inr ⟨a.val, (Finset.mem_filter.mp a.prop).1, (Finset.mem_filter.mp a.prop).2, rfl⟩⟩

omit [Fintype α] in
@[simp] private theorem layerUpperVertex_label (hj : j ∉ A) (a : LayerUpper A j) :
    (layerUpperVertex hj a).val.erase j = {a.val} := layerVertex_label ..

private def layerPairVertex (hj : j ∉ A) (T : LayerTriangle A)
    (P : T.val.powersetCard 2) : LayerVertices A j :=
  layerVertex hj P.val ⟨(Finset.mem_powersetCard.mp P.prop).1.trans T.prop.1,
    Or.inl (Finset.mem_powersetCard.mp P.prop).2⟩

omit [Fintype α] in
@[simp] private theorem layerPairVertex_label (hj : j ∉ A) (T : LayerTriangle A)
    (P : T.val.powersetCard 2) : (layerPairVertex hj T P).val.erase j = P.val := layerVertex_label ..

private def layerTrianglePairs (hj : j ∉ A) (T : LayerTriangle A) : Finset (LayerVertices A j) :=
  (T.val.powersetCard 2).attach.image (layerPairVertex hj T)

omit [Fintype α] in
private theorem layerTrianglePairs_labels (hj : j ∉ A) (T : LayerTriangle A) :
    scaleThreeLinkLayerLabels A j (layerTrianglePairs hj T) = T.val.powersetCard 2 := by
  rw [scaleThreeLinkLayerLabels, layerTrianglePairs, Finset.image_image]
  change (T.val.powersetCard 2).attach.image
    (fun P => (layerPairVertex hj T P).val.erase j) = _
  simp

omit [Fintype α] in
private theorem layerTrianglePairs_card (hj : j ∉ A) (T : LayerTriangle A) :
    (layerTrianglePairs hj T).card = 3 := by
  rw [layerTrianglePairs, Finset.card_image_of_injective]
  · simp [Finset.card_powersetCard, T.prop.2]
  · intro P Q h
    apply Subtype.ext
    simpa only [layerPairVertex_label] using congrArg (fun v : LayerVertices A j => v.val.erase j) h

private def layerTetrahedron (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j) :
    Finset (LayerVertices A j) := insert (layerUpperVertex hj a) (layerTrianglePairs hj T)

omit [Fintype α] in
private theorem layerTetrahedron_labels (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j) :
    scaleThreeLinkLayerLabels A j (layerTetrahedron hj T a) = insert {a.val} (T.val.powersetCard 2) := by
  change (insert (layerUpperVertex hj a) (layerTrianglePairs hj T)).image (fun v => v.val.erase j) = _
  rw [Finset.image_insert, layerUpperVertex_label]
  exact congrArg (insert {a.val}) (layerTrianglePairs_labels hj T)

omit [Fintype α] in
private theorem layerUpperVertex_not_mem_pairs (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j) :
    layerUpperVertex hj a ∉ layerTrianglePairs hj T := by
  intro h
  have hp : (layerUpperVertex hj a).val.erase j ∈
      scaleThreeLinkLayerLabels A j (layerTrianglePairs hj T) := Finset.mem_image_of_mem _ h
  rw [layerTrianglePairs_labels, layerUpperVertex_label] at hp
  have hc := (Finset.mem_powersetCard.mp hp).2
  simp at hc

omit [Fintype α] in
private theorem layerTetrahedron_card (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j) :
    (layerTetrahedron hj T a).card = 4 := by
  rw [layerTetrahedron, Finset.card_insert_of_notMem (layerUpperVertex_not_mem_pairs hj T a),
    layerTrianglePairs_card]

omit [Fintype α] in
private theorem layerTetrahedron_outside (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j)
    (v : LayerVertices A j) (hv : v ∈ layerTetrahedron hj T a) : j ∈ v.val := by
  rcases Finset.mem_insert.mp hv with rfl | h
  · exact Finset.mem_insert_self _ _
  · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_insert_self _ _

private theorem layerTetrahedron_face (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j) :
    layerTetrahedron hj T a ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) := by
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  intro v hv w hw hne
  refine ⟨hne, ?_⟩
  rw [← scaleThree_layer_dist_erase (layerTetrahedron_outside hj T a v hv)
    (layerTetrahedron_outside hj T a w hw)]
  have hv' : v.val.erase j ∈ scaleThreeLinkLayerLabels A j (layerTetrahedron hj T a) :=
    Finset.mem_image_of_mem _ hv
  have hw' : w.val.erase j ∈ scaleThreeLinkLayerLabels A j (layerTetrahedron hj T a) :=
    Finset.mem_image_of_mem _ hw
  rw [layerTetrahedron_labels, Finset.mem_insert] at hv' hw'
  have hd := dist_add_inter (v.val.erase j) (w.val.erase j)
  rcases hv' with hv' | hv' <;> rcases hw' with hw' | hw'
  · rw [hv', hw']
    simp
  · have hc : (v.val.erase j).card = 1 := by rw [hv', Finset.card_singleton]
    rw [hc, (Finset.mem_powersetCard.mp hw').2] at hd
    omega
  · have hc : (w.val.erase j).card = 1 := by rw [hw', Finset.card_singleton]
    rw [hc, (Finset.mem_powersetCard.mp hv').2] at hd
    omega
  · exact (Finset.card_le_card (by
      intro x hx
      exact (Finset.mem_symmDiff.mp hx).elim (fun h => (Finset.mem_powersetCard.mp hv').1 h.1)
        (fun h => (Finset.mem_powersetCard.mp hw').1 h.1))).trans T.prop.2.le

omit [Fintype α] in
private theorem subset_of_pairs_subset {T U : Finset α} (hT : 2 ≤ T.card)
    (h : T.powersetCard 2 ⊆ U.powersetCard 2) : T ⊆ U := by
  intro a ha
  have hcard : (T.erase a).card ≠ 0 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := Finset.card_ne_zero.mp hcard
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have habT : ({a,b} : Finset α) ∈ T.powersetCard 2 := Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hb)), by simp [hab]⟩
  exact (Finset.mem_powersetCard.mp (h habT)).1 (Finset.mem_insert_self _ _)

private def layerStar (A : Finset α) (j : α) : Finset (LayerVertices A j) → Prop :=
  starClusterFace (scaleThreeRipsGraph (scaleThreeLinkThroughLayer A j))
    {v | v.val ∈ scaleThreeLinkBeforeLayer A j}

omit [Fintype α] in
private theorem layerStar_subset {S F : Finset (LayerVertices A j)} (hF : layerStar A j F)
    (h : S ⊆ F) : layerStar A j S := by
  obtain ⟨o, ho, hc⟩ := hF
  exact ⟨o, ho, hc.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert _ h))⟩

omit [Fintype α] in
private theorem layerStar_of_oldVertex {F : Finset (LayerVertices A j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) {o : LayerVertices A j}
    (ho : o ∈ F) (hoE : o.val ∈ scaleThreeLinkBeforeLayer A j) : layerStar A j F :=
  ⟨o, hoE, by simpa only [Finset.insert_eq_of_mem ho] using hF.2⟩

private theorem layerTetrahedron_not_star (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j)
    (ha : a.val ∉ T.val) : ¬ layerStar A j (layerTetrahedron hj T a) := by
  change ¬ starClusterFace _ _ (layerTetrahedron hj T a)
  apply (scaleThreeLinkLayer_outsideStar_iff_triangle hj (layerTetrahedron_face hj T a) ?_).mpr
  · change ∃ U ⊆ A, U.card = 3 ∧
      (scaleThreeLinkLayerLabels A j (layerTetrahedron hj T a)).filter (fun P => P.card = 2) =
        U.powersetCard 2 ∧ _
    refine ⟨T.val, T.prop.1, T.prop.2, ?_, ?_⟩
    · rw [layerTetrahedron_labels]
      ext P
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_powersetCard]
      constructor
      · rintro ⟨rfl | h, hc⟩
        · simp at hc
        · exact h
      · exact fun h => ⟨Or.inr h, h.2⟩
    · rw [layerTetrahedron_labels]
      exact ⟨{a.val}, Finset.mem_insert_self _ _, Finset.card_singleton _, fun h => ha (h (Finset.mem_singleton_self _))⟩
  · intro v hv hvE
    exact (lt_irrefl _) (hvE.2 j (layerTetrahedron_outside hj T a v hv) hj)

omit [Fintype α] in
private theorem layerTetrahedron_triangle_determined (hj : j ∉ A) {F : Finset (LayerVertices A j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) (hn : ¬ layerStar A j F)
    (T : LayerTriangle A) (hTF : layerTrianglePairs hj T ⊆ F) :
    (scaleThreeLinkLayerLabels A j F).filter (fun P => P.card = 2) = T.val.powersetCard 2 := by
  have hout : ∀ v ∈ F, v.val ∉ scaleThreeLinkBeforeLayer A j :=
    fun v hv ho => hn (layerStar_of_oldVertex hF hv ho)
  obtain ⟨U, hUA, hU, hget, _⟩ := (scaleThreeLinkLayer_outsideStar_iff_triangle hj hF hout).mp hn
  have hTU : T.val.powersetCard 2 ⊆ U.powersetCard 2 := by
    intro P hP
    have h := Finset.image_subset_image (f := fun v : LayerVertices A j => v.val.erase j) hTF
    change scaleThreeLinkLayerLabels A j (layerTrianglePairs hj T) ⊆ scaleThreeLinkLayerLabels A j F at h
    rw [layerTrianglePairs_labels] at h
    exact hget ▸ Finset.mem_filter.mpr ⟨h hP, (Finset.mem_powersetCard.mp hP).2⟩
  have hEq : T.val = U := Finset.eq_of_subset_of_card_le
    (subset_of_pairs_subset (by rw [T.prop.2]; decide) hTU) (hU.trans T.prop.2.symm).le
  exact hEq.symm ▸ hget


omit [Fintype α] in
private theorem layer_label_injective {v w : LayerVertices A j} (hv : j ∈ v.val) (hw : j ∈ w.val)
    (h : v.val.erase j = w.val.erase j) : v = w := by
  apply Subtype.ext
  have he := congrArg (insert j) h
  rw [Finset.insert_erase hv, Finset.insert_erase hw] at he
  exact he

omit [Fintype α] in
private theorem layerUpperVertex_injective (hj : j ∉ A) : Function.Injective (layerUpperVertex hj) := by
  intro a b he
  have hh := congrArg (fun v : LayerVertices A j => v.val.erase j) he
  rw [layerUpperVertex_label, layerUpperVertex_label, Finset.singleton_inj] at hh
  exact Subtype.ext hh

omit [Fintype α] in
private theorem layer_shape {v : LayerVertices A j} (hj : j ∉ A) (hv : j ∈ v.val) :
    v.val.erase j ⊆ A ∧ (v.val.erase j).card = 2 ∨
      ∃ a : LayerUpper A j, v = layerUpperVertex hj a := by
  have h : v.val ∈ scaleThreeTranslatedLink A := v.prop.1
  rcases h with hs | ⟨k, hk, P, hP, he, hsize⟩
  · exact (hj (hs.1 hv)).elim
  · have hjk : j = k := (Finset.mem_insert.mp (he ▸ hv)).resolve_right (fun h => hj (hP h))
    subst k
    rcases hsize with h | ⟨a, ha, hja, rfl⟩
    · rw [he, Finset.erase_insert (fun h => hj (hP h))]
      exact Or.inl ⟨hP, h⟩
    · exact Or.inr ⟨⟨a, Finset.mem_filter.mpr ⟨ha, hja⟩⟩, Subtype.ext he⟩

omit [Fintype α] in
private theorem layerTetrahedron_upper_mem_iff (hj : j ∉ A) (T : LayerTriangle A) (a b : LayerUpper A j) :
    layerUpperVertex hj a ∈ layerTetrahedron hj T b ↔ a = b := by
  rw [layerTetrahedron, Finset.mem_insert]
  simp [layerUpperVertex_not_mem_pairs, (layerUpperVertex_injective hj).eq_iff]

omit [Fintype α] in
private theorem layerTrianglePairs_subset_tetrahedron (hj : j ∉ A) (T : LayerTriangle A)
    (a : LayerUpper A j) : layerTrianglePairs hj T ⊆ layerTetrahedron hj T a :=
  Finset.subset_insert _ _

omit [Fintype α] in
private theorem layerPairs_subset_of_labels {F : Finset (LayerVertices A j)} (hj : j ∉ A)
    (T : LayerTriangle A) (hF : ∀ v ∈ F, j ∈ v.val)
    (ht : T.val.powersetCard 2 ⊆ scaleThreeLinkLayerLabels A j F) : layerTrianglePairs hj T ⊆ F := by
  intro v hv
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (ht p.prop)
  have he' : w = layerPairVertex hj T p :=
    layer_label_injective (hF w hw) (Finset.mem_insert_self _ _) (by simpa only [layerPairVertex_label] using he)
  exact he' ▸ hw

omit [Fintype α] in
/-- The nonstar part of a layer face consists of its three pair vertices and
some of the upper singletons. At least one of the singletons is outside the
triangle. -/
private theorem layer_outsideStar_decomp (hj : j ∉ A) {F : Finset (LayerVertices A j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) (hn : ¬ layerStar A j F) :
    ∃ (T : LayerTriangle A) (L : Finset (LayerUpper A j)),
      F = layerTrianglePairs hj T ∪ L.image (layerUpperVertex hj) ∧
      ∃ a ∈ L, a.val ∉ T.val := by
  have hout : ∀ v ∈ F, v.val ∉ scaleThreeLinkBeforeLayer A j :=
    fun v hv ho => hn (layerStar_of_oldVertex hF hv ho)
  have hjF (v : LayerVertices A j) (hv : v ∈ F) : j ∈ v.val :=
    scaleThree_layer_new_pos v.prop (hout v hv)
  obtain ⟨T, ht, htCard, hEq, P, hP, hP1, hPT⟩ :=
    (scaleThreeLinkLayer_outsideStar_iff_triangle hj hF hout).mp hn
  let tri : LayerTriangle A := ⟨T, ht, htCard⟩
  let L : Finset (LayerUpper A j) := Finset.univ.filter fun a => layerUpperVertex hj a ∈ F
  have hl (a : LayerUpper A j) : a ∈ L ↔ layerUpperVertex hj a ∈ F := by simp [L]
  have hpairs : layerTrianglePairs hj tri ⊆ F := layerPairs_subset_of_labels hj tri hjF
    (fun p hp => (Finset.mem_filter.mp (hEq.symm ▸ hp)).1)
  refine ⟨tri, L, ?_, ?_⟩
  · apply Finset.Subset.antisymm
    · intro v hv
      rcases layer_shape hj (hjF v hv) with ⟨_, hP2⟩ | ⟨a, rfl⟩
      · have hm : v.val.erase j ∈ T.powersetCard 2 := hEq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hv, hP2⟩
        let Q : tri.val.powersetCard 2 := ⟨_, hm⟩
        have he : v = layerPairVertex hj tri Q := layer_label_injective (hjF v hv)
          (Finset.mem_insert_self _ _) (by simp [Q])
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨Q, Finset.mem_attach _ Q, he.symm⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a, (hl a).mpr hv, rfl⟩))
    · exact Finset.union_subset hpairs (fun v hv => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact (hl a).mp ha)
  · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hP
    rcases layer_shape hj (hjF v hv) with ⟨_, hp2⟩ | ⟨a, rfl⟩
    · rw [he] at hp2
      omega
    · refine ⟨a, (hl a).mpr hv, fun ha => hPT ?_⟩
      rw [← he, layerUpperVertex_label]
      exact Finset.singleton_subset_iff.mpr ha

omit [Fintype α] in
private theorem layerPairs_subset_of_tetrahedron_subset {F : Finset (LayerVertices A j)}
    (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j) (h : layerTetrahedron hj T a ⊆ F) :
    layerTrianglePairs hj T ⊆ F := (layerTrianglePairs_subset_tetrahedron hj T a).trans h

private theorem layerTetrahedron_proper_star (hj : j ∉ A) (T : LayerTriangle A) (a : LayerUpper A j)
    (ha : a.val ∉ T.val) (S : Finset (LayerVertices A j)) (hs : S ⊂ layerTetrahedron hj T a)
    (hsn : S.Nonempty) : layerStar A j S := by
  by_contra hn
  have hf := (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)).isRelLowerSet_faces
    (layerTetrahedron_face hj T a) |>.2 hs.le hsn
  obtain ⟨U, L, he, b, hb, _⟩ := layer_outsideStar_decomp hj hf hn
  have hUsub : layerTrianglePairs hj U ⊆ S := he.symm ▸ Finset.subset_union_left
  have hEq := layerTetrahedron_triangle_determined hj (layerTetrahedron_face hj T a)
    (layerTetrahedron_not_star hj T a ha) U (hUsub.trans hs.le)
  have hT := layerTetrahedron_triangle_determined hj (layerTetrahedron_face hj T a)
    (layerTetrahedron_not_star hj T a ha) T (layerTrianglePairs_subset_tetrahedron hj T a)
  have he' : U = T := by
    apply Subtype.ext
    exact Finset.Subset.antisymm
      (subset_of_pairs_subset (by rw [U.prop.2]; decide) (hEq.symm.trans hT).le)
      (subset_of_pairs_subset (by rw [T.prop.2]; decide) (hT.symm.trans hEq).le)
  subst U
  have hbS : layerUpperVertex hj b ∈ S := he.symm ▸
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hb))
  have hba := (layerTetrahedron_upper_mem_iff hj T b a).mp (hs.le hbS)
  subst b
  exact hs.not_ge (Finset.insert_subset hbS hUsub)


omit [Fintype α] in
private theorem layerSameTriangle {F : Finset (LayerVertices A j)} (hj : j ∉ A)
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) (hn : ¬ layerStar A j F)
    {T U : LayerTriangle A} (hT : layerTrianglePairs hj T ⊆ F) (hU : layerTrianglePairs hj U ⊆ F) : T = U := by
  have h := (layerTetrahedron_triangle_determined hj hF hn T hT).symm.trans
    (layerTetrahedron_triangle_determined hj hF hn U hU)
  apply Subtype.ext
  exact Finset.Subset.antisymm
    (subset_of_pairs_subset (by rw [T.prop.2]; decide) h.le)
    (subset_of_pairs_subset (by rw [U.prop.2]; decide) h.symm.le)

private theorem layerTetrahedron_subset_retained {hj : j ∉ A} {T U : LayerTriangle A}
    {a b : LayerUpper A j} (hb : b.val ∉ U.val)
    (h : layerTetrahedron hj T a ⊆ layerTetrahedron hj U b) : T = U ∧ a = b := by
  have hEq := layerSameTriangle hj (layerTetrahedron_face hj U b) (layerTetrahedron_not_star hj U b hb)
    ((layerTrianglePairs_subset_tetrahedron hj T a).trans h) (layerTrianglePairs_subset_tetrahedron hj U b)
  exact ⟨hEq, (layerTetrahedron_upper_mem_iff hj U a b).mp (h (Finset.mem_insert_self _ _))⟩

omit [Fintype α] in
private theorem layer_insert_upper_face (hj : j ∉ A) (a : LayerUpper A j) {F : Finset (LayerVertices A j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
    (hout : ∀ v ∈ F, v.val ∉ scaleThreeLinkBeforeLayer A j) :
    insert (layerUpperVertex hj a) F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) := by
  let G := scaleThreeRipsGraph (scaleThreeLinkThroughLayer A j)
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  change G.IsClique ((insert (layerUpperVertex hj a) F : Finset (LayerVertices A j)) : Set (LayerVertices A j))
  rw [Finset.coe_insert, G.isClique_insert]
  refine ⟨hF.2, fun v hv hne => ⟨hne, ?_⟩⟩
  have hjv : j ∈ v.val := scaleThree_layer_new_pos v.prop (hout v hv)
  have hjw : j ∈ (layerUpperVertex hj a).val := Finset.mem_insert_self _ _
  change ((layerUpperVertex hj a).val ∆ v.val).card ≤ 3
  rw [← scaleThree_layer_dist_erase hjw hjv, layerUpperVertex_label]
  have hdist := dist_add_inter ({a.val} : Finset α) (v.val.erase j)
  rw [Finset.card_singleton] at hdist
  rcases (scaleThree_layer_erase hj v.prop.1 hjv).2 <;> omega

variable {H : Finset (LayerUpper A j)}

private def layerPivot (hupper : H.Nonempty) (T : LayerTriangle A) : LayerUpper A j :=
  if h : ∃ a ∈ H, a.val ∈ T.val then h.choose else hupper.choose

omit [Fintype α] in
private theorem layerPivot_mem_allowed (hupper : H.Nonempty) (T : LayerTriangle A) :
    layerPivot hupper T ∈ H := by
  by_cases h : ∃ a ∈ H, a.val ∈ T.val
  · rw [layerPivot, dite_eq_left h]
    exact h.choose_spec.1
  · rw [layerPivot, dite_eq_right h]
    exact hupper.choose_spec

omit [Fintype α] in
private theorem layerPivot_mem (hupper : H.Nonempty) (T : LayerTriangle A)
    (h : ∃ a ∈ H, a.val ∈ T.val) : (layerPivot hupper T).val ∈ T.val := by
  rw [layerPivot, dite_eq_left h]
  exact h.choose_spec.2

private def layerRemovedFaces (hj : j ∉ A) (hupper : H.Nonempty) :
    Finset (Finset (LayerVertices A j)) :=
  (Finset.univ.filter fun p : LayerTriangle A × LayerUpper A j =>
    p.2.val ∉ p.1.val ∧ p.2 ≠ layerPivot hupper p.1).image
      (fun p => layerTetrahedron hj p.1 p.2)

private def layerKeptTriangles (H : Finset (LayerUpper A j)) (B : Finset (LayerTriangle A)) :
    Finset (LayerTriangle A) :=
  B.filter (fun T => ∀ a ∈ H, a.val ∉ T.val)

private def layerKeptFaces (hj : j ∉ A) (hupper : H.Nonempty) (B : Finset (LayerTriangle A)) :
    Finset (Finset (LayerVertices A j)) :=
  (layerKeptTriangles H B).image (fun T => layerTetrahedron hj T (layerPivot hupper T))

private theorem layerRemovedFaces_mem_iff (hj : j ∉ A) (hupper : H.Nonempty)
    {U : Finset (LayerVertices A j)} : U ∈ layerRemovedFaces hj hupper ↔
    ∃ (T : LayerTriangle A) (a : LayerUpper A j), a.val ∉ T.val ∧ a ≠ layerPivot hupper T ∧
      layerTetrahedron hj T a = U := by
  simp [layerRemovedFaces, Prod.exists, and_assoc]

private theorem layerKeptFaces_mem_iff (hj : j ∉ A) (hupper : H.Nonempty)
    {B : Finset (LayerTriangle A)} {U : Finset (LayerVertices A j)} : U ∈ layerKeptFaces hj hupper B ↔
    ∃ T ∈ B, (∀ a ∈ H, a.val ∉ T.val) ∧
      layerTetrahedron hj T (layerPivot hupper T) = U := by
  simp [layerKeptFaces, layerKeptTriangles, and_assoc]

private theorem layerRemoval_center (hj : j ∉ A) (hupper : H.Nonempty)
    {U : Finset (LayerVertices A j)} (hu : U ∈ layerRemovedFaces hj hupper) :
    ∃ a ∈ H, layerUpperVertex hj a ∉ U ∧ ∀ F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j),
      U ⊆ F → insert (layerUpperVertex hj a) F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) ∧
      ∀ W ∈ layerRemovedFaces hj hupper, W ⊆ insert (layerUpperVertex hj a) F → W ⊆ F := by
  obtain ⟨T, a, ha, hp, rfl⟩ := (layerRemovedFaces_mem_iff hj hupper).mp hu
  let v := layerUpperVertex hj (layerPivot hupper T)
  refine ⟨layerPivot hupper T, layerPivot_mem_allowed hupper T,
    fun hh => hp ((layerTetrahedron_upper_mem_iff hj T _ _).mp hh).symm, ?_⟩
  intro F hF hUF
  have hno : ¬ layerStar A j F := fun h => layerTetrahedron_not_star hj T a ha (layerStar_subset h hUF)
  have hout : ∀ v ∈ F, v.val ∉ scaleThreeLinkBeforeLayer A j :=
    fun v hv ho => hno (layerStar_of_oldVertex hF hv ho)
  have hinsert := layer_insert_upper_face hj (layerPivot hupper T) hF hout
  have hnin : ¬ layerStar A j (insert v F) := fun h => hno (layerStar_subset h (Finset.subset_insert _ _))
  refine ⟨hinsert, ?_⟩
  intro W hW hw
  obtain ⟨Q, b, _, hb, rfl⟩ := (layerRemovedFaces_mem_iff hj hupper).mp hW
  have hEq := layerSameTriangle hj hinsert hnin
    ((layerPairs_subset_of_tetrahedron_subset hj T a hUF).trans (Finset.subset_insert _ _))
    (layerPairs_subset_of_tetrahedron_subset hj Q b hw)
  subst Q
  have hnot : v ∉ layerTetrahedron hj T b := fun he => hb
    ((layerTetrahedron_upper_mem_iff hj T (layerPivot hupper T) b).mp he).symm
  exact fun w hwm => (Finset.mem_insert.mp (hw hwm)).resolve_left (fun h => hnot (by simpa only [h] using hwm))

private theorem layerNormalForm_support (hj : j ∉ A) (hupper : H.Nonempty)
    {B : Finset (LayerTriangle A)} {F : Finset (LayerVertices A j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
    (hUpper : ∀ a, layerUpperVertex hj a ∈ F → a ∈ H)
    (hTriangle : ∀ T, layerTrianglePairs hj T ⊆ F → T ∈ B) :
    (∀ W ∈ layerRemovedFaces hj hupper, ¬ W ⊆ F) ↔
      layerStar A j F ∨ ∃ U ∈ layerKeptFaces hj hupper B, F ⊆ U := by
  constructor
  · intro hn
    by_cases hstar : layerStar A j F
    · exact Or.inl hstar
    · right
      obtain ⟨T, L, he, a, ha, haT⟩ := layer_outsideStar_decomp hj hF hstar
      have hpairs : layerTrianglePairs hj T ⊆ F := he.symm ▸ Finset.subset_union_left
      have hUpperInFace (b : LayerUpper A j) (hb : b ∈ L) : layerUpperVertex hj b ∈ F :=
        he.symm ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hb))
      have hAll (b : LayerUpper A j) (hb : b ∈ L) (hbT : b.val ∉ T.val) : b = layerPivot hupper T := by
        by_contra hb'
        exact hn _ ((layerRemovedFaces_mem_iff hj hupper).mpr ⟨T, b, hbT, hb', rfl⟩)
          (Finset.insert_subset (hUpperInFace b hb) hpairs)
      have hap := hAll a ha haT
      have hPivotT : (layerPivot hupper T).val ∉ T.val := hap ▸ haT
      have hnT (b : LayerUpper A j) (hb : b ∈ H) : b.val ∉ T.val := fun h =>
        hPivotT (layerPivot_mem hupper T ⟨b, hb, h⟩)
      refine ⟨layerTetrahedron hj T (layerPivot hupper T),
        (layerKeptFaces_mem_iff hj hupper).mpr ⟨T, hTriangle T hpairs, hnT, rfl⟩, ?_⟩
      rw [he]
      apply Finset.union_subset (layerTrianglePairs_subset_tetrahedron _ _ _)
      intro v hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact (layerTetrahedron_upper_mem_iff hj T b _).mpr (hAll b hb (hnT b (hUpper b (hUpperInFace b hb))))
  · rintro (hs | ⟨U, hU, hFU⟩) W hw hWF
    · obtain ⟨T, a, ha, _, rfl⟩ := (layerRemovedFaces_mem_iff hj hupper).mp hw
      exact layerTetrahedron_not_star hj T a ha (layerStar_subset hs hWF)
    · obtain ⟨T, _, hT, rfl⟩ := (layerKeptFaces_mem_iff hj hupper).mp hU
      obtain ⟨Q, b, _, hb, rfl⟩ := (layerRemovedFaces_mem_iff hj hupper).mp hw
      obtain ⟨hEq, he⟩ := layerTetrahedron_subset_retained
        (hT _ (layerPivot_mem_allowed hupper T)) (hWF.trans hFU)
      exact hb (hEq.symm ▸ he)

private theorem layerKeptFaces_card (hj : j ∉ A) (hupper : H.Nonempty)
    (B : Finset (LayerTriangle A)) : (layerKeptFaces hj hupper B).card = (layerKeptTriangles H B).card := by
  rw [layerKeptFaces, Finset.card_image_of_injOn]
  intro T _ U hU he
  have hb := (Finset.mem_filter.mp hU).2 _ (layerPivot_mem_allowed hupper U)
  exact (layerTetrahedron_subset_retained hb he.le).1

private theorem layerKeptTriangles_univ_card (hj : j ∉ A) :
    (layerKeptTriangles (univ : Finset (LayerUpper A j)) (univ : Finset (LayerTriangle A))).card =
      (A.filter (· < j)).card.choose 3 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_bij (fun T _ => T.val)
  · intro T hT
    refine Finset.mem_powersetCard.mpr ⟨?_, T.prop.2⟩
    intro a ha
    refine Finset.mem_filter.mpr ⟨T.prop.1 ha, ?_⟩
    rcases lt_trichotomy a j with hal | hae | hag
    · exact hal
    · exact (hj (hae ▸ T.prop.1 ha)).elim
    · have hn := (Finset.mem_filter.mp hT).2
      exact (hn ⟨a, Finset.mem_filter.mpr ⟨T.prop.1 ha, hag⟩⟩ (Finset.mem_univ _) ha).elim
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro T hT
    obtain ⟨hTsub, hTc⟩ := Finset.mem_powersetCard.mp hT
    let t : LayerTriangle A := ⟨T, hTsub.trans (Finset.filter_subset _ _), hTc⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    intro a _ ha
    exact (Finset.mem_filter.mp (hTsub ha)).2.asymm (Finset.mem_filter.mp a.prop).2

/-- The outside layer at `j` contributes one three-sphere for each triangle
strictly below `j`, provided that some coordinate of `A` is above `j`. -/
def scaleThreeLinkLayerSphereCount (A : Finset α) (j : α) : ℕ :=
  if j ∉ A ∧ (A.filter (j < ·)).Nonempty then (A.filter (· < j)).card.choose 3 else 0

private theorem scaleThreeLinkLayer_starCluster_onFaces (A : Finset α) {j : α} (hj : j ∉ A)
    (Q : Finset (Finset α) → Prop)
    (hLower : ∀ ⦃F T⦄, Q F → T ⊆ F → Q T)
    (hInsert : ∀ ⦃F : Finset (LayerVertices A j)⦄ ⦃c : LayerVertices A j⦄,
      Q (F.image Subtype.val) → c.val ⊆ A → (∃ v ∈ F, j ∈ v.val) →
      insert c F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) →
      Q ((insert c F).image Subtype.val)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => layerStar A j F ∧ Q (F.image Subtype.val)) ≃ₕ
      realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => Q (F.image Subtype.val))) := by
  let D := scaleThreeLinkThroughLayer A j
  let E := scaleThreeLinkBeforeLayer A j
  let G := scaleThreeRipsGraph D
  let O : Set D := {v | v.val ∈ E}
  let P (F : Finset D) := Q (F.image Subtype.val)
  obtain ⟨es⟩ := starClusterRealizationEquiv_onFaces_of_centerCondition (G := G) (O := O) (fun v => v.val ⊆ A) P
    (fun {_ _} _ hp ht _ => hLower hp (Finset.image_subset_image ht)) (fun {_ _} _ hc hp h hF => by
      obtain ⟨v, hv, hn⟩ := h
      exact hInsert hp hc ⟨v, hv, scaleThree_layer_new_pos v.prop hn⟩ hF)
    (scaleThreeLinkLayer_centers_inCore A hj)
  let eG := cliqueComplexIsoOfGraphIso (scaleThreeLinkLayer_graphIso A j)
  let eq := realizationOnFacesHomeomorphOfIso eG (fun T : Finset O => P (T.image Subtype.val))
    (fun T : Finset E => Q (T.image Subtype.val)) (fun T => by
      change Q ((T.image (Subtype.val : O → D)).image Subtype.val) ↔
        Q ((T.image eG.toEquiv).image Subtype.val)
      rw [Finset.image_image, Finset.image_image]
      rfl)
  exact ⟨es.trans eq.toHomotopyEquiv⟩

private theorem scaleThreeLinkLayer_mixedWedge_restricted (A : Finset α) {j : α} (hj : j ∉ A)
    (H : Finset (LayerUpper A j)) (B : Finset (LayerTriangle A))
    (Q : Finset (Finset α) → Prop)
    (hLower : ∀ ⦃F T⦄, Q F → T ⊆ F → Q T)
    (hOldInsert : ∀ ⦃F : Finset (LayerVertices A j)⦄ ⦃c : LayerVertices A j⦄,
      Q (F.image Subtype.val) → c.val ⊆ A → (∃ v ∈ F, j ∈ v.val) →
      insert c F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) →
      Q ((insert c F).image Subtype.val))
    (hUpperInsert : ∀ (F : Finset (LayerVertices A j)) (c : LayerUpper A j),
      Q (F.image Subtype.val) → c ∈ H → (∃ v ∈ F, j ∈ v.val) →
      insert (layerUpperVertex hj c) F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) →
      Q ((insert (layerUpperVertex hj c) F).image Subtype.val))
    (hUpper : ∀ (F : Finset (LayerVertices A j)), Q (F.image Subtype.val) →
      ∀ c, layerUpperVertex hj c ∈ F → c ∈ H)
    (hTriangle : ∀ (F : Finset (LayerVertices A j)), Q (F.image Subtype.val) →
      ∀ T, layerTrianglePairs hj T ⊆ F → T ∈ B)
    (hKept : ∀ T ∈ B, ∀ c ∈ H, Q ((layerTetrahedron hj T c).image Subtype.val))
    (a b : ℕ)
    (eOld : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + (if H.Nonempty then (layerKeptTriangles H B).card else 0)))) := by
  let D := scaleThreeLinkThroughLayer A j
  let K := scaleThreeRipsComplex D
  let P (F : Finset D) := Q (F.image Subtype.val)
  let S (F : Finset D) := layerStar A j F ∧ P F
  have hP {F T : Finset D} (hp : P F) (ht : T ⊆ F) : P T :=
    hLower hp (Finset.image_subset_image ht)
  have hS : ∀ ⦃F T⦄, F ∈ K → S F → T ⊆ F → T.Nonempty → S T :=
    fun {_ _} _ hp ht _ => ⟨layerStar_subset hp.1 ht, hP hp.2 ht⟩
  obtain ⟨es⟩ := scaleThreeLinkLayer_starCluster_onFaces A hj Q hLower hOldInsert
  let eBase : realizationOnFaces K S ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b) :=
    es.trans eOld
  by_cases hu : H.Nonempty
  · let R := layerRemovedFaces hj hu
    let C := layerKeptFaces hj hu B
    have kept (U : Finset D) (hU : U ∈ C) :
        U ∈ K ∧ U.card = 4 ∧ P U ∧ ¬ layerStar A j U ∧
          ∀ T ⊂ U, T.Nonempty → layerStar A j T := by
      obtain ⟨T, hT, hDisj, rfl⟩ := (layerKeptFaces_mem_iff hj hu).mp hU
      let c := layerPivot hu T
      have hc := layerPivot_mem_allowed hu T
      exact ⟨layerTetrahedron_face hj T c, layerTetrahedron_card hj T c, hKept T hT c hc,
        layerTetrahedron_not_star hj T c (hDisj c hc), layerTetrahedron_proper_star hj T c (hDisj c hc)⟩
    obtain ⟨eFold⟩ := realizationFaceFamilyRemovalEquiv K P (fun {_ _} _ hp ht _ => hP hp ht) R
      (fun U hU => by
        obtain ⟨T, w, _, _, rfl⟩ := (layerRemovedFaces_mem_iff hj hu).mp hU
        exact Finset.insert_nonempty _ _)
      (fun U hU => by
        obtain ⟨c, hc, hcenter, h⟩ := layerRemoval_center hj hu hU
        refine ⟨layerUpperVertex hj c, hcenter, fun F hF hPF hUF => ?_⟩
        obtain ⟨hf, hr⟩ := h F hF hUF
        obtain ⟨T, w, _, _, rfl⟩ := (layerRemovedFaces_mem_iff hj hu).mp hU
        exact ⟨hf, hUpperInsert F c hPF hc
          ⟨layerUpperVertex hj w, hUF (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩ hf, hr⟩)
    have hEq : Set.ofPred (fun x : geometricRealization K =>
        P x.val.weights.support ∧ ∀ U ∈ R, ¬ U ⊆ x.val.weights.support) =
        Set.ofPred (fun x : geometricRealization K =>
          S x.val.weights.support ∨ ∃ U ∈ C, x.val.weights.support ⊆ U) := by
      ext x
      let F := x.val.weights.support
      change (P F ∧ ∀ U ∈ R, ¬ U ⊆ F) ↔ (layerStar A j F ∧ P F) ∨ ∃ U ∈ C, F ⊆ U
      have hNormal (hp : P F) :=
        layerNormalForm_support hj hu (B := B) x.prop (hUpper F hp) (hTriangle F hp)
      constructor
      · rintro ⟨hp, hR⟩
        exact ((hNormal hp).mp hR).imp (fun hs => ⟨hs, hp⟩) id
      · intro h
        have hp : P F := by
          rcases h with ⟨_, hp⟩ | ⟨U, hU, hFU⟩
          · exact hp
          · exact hP (kept U hU).2.2.1 hFU
        exact ⟨hp, (hNormal hp).mpr (h.imp And.left id)⟩
    obtain ⟨eWedge⟩ := realizationFacetFamilyAttachmentWedgeEquiv K S hS
      (show 2 < 6 by decide) a b eBase C (fun U hU => by
        obtain ⟨hf, hc, hp, hn, hb⟩ := kept U hU
        exact ⟨hf, hc, fun h => hn h.1, fun T ht hT => ⟨hb T ht hT, hP hp ht.le⟩⟩)
    rw [ite_eq_left hu, ← layerKeptFaces_card hj hu B]
    exact ⟨eFold.trans ((Homeomorph.setCongr hEq).toHomotopyEquiv.trans eWedge)⟩
  · have hAll (x : realizationOnFaces K P) : layerStar A j x.val.val.weights.support := by
      by_contra hn
      obtain ⟨_, L, he, c, hc, _⟩ := layer_outsideStar_decomp hj x.val.prop hn
      have hav : layerUpperVertex hj c ∈ x.val.val.weights.support :=
        he.symm ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hc))
      exact hu ⟨c, hUpper _ x.prop c hav⟩
    let e : realizationOnFaces K P ≃ₜ realizationOnFaces K S :=
      ⟨⟨fun x => ⟨x.val, hAll x, x.prop⟩, fun x => ⟨x.val, x.prop.2⟩,
        fun _ => rfl, fun _ => rfl⟩,
        continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
    rw [ite_eq_right hu, Nat.add_zero]
    exact ⟨e.toHomotopyEquiv.trans eBase⟩

private theorem scaleThreeLinkLayer_mixedWedge_onFaces_of_insert (A : Finset α) {j : α} (hj : j ∉ A)
    (Q : Finset (Finset α) → Prop)
    (hLower : ∀ ⦃F T⦄, Q F → T ⊆ F → Q T)
    (hSmall : ∀ F : Finset (LayerVertices A j), F.card ≤ 4 → (∀ v ∈ F, j ∈ v.val) →
      Q (F.image Subtype.val))
    (hInsert : ∀ ⦃F : Finset (LayerVertices A j)⦄ ⦃c : LayerVertices A j⦄,
      Q (F.image Subtype.val) → (c.val ⊆ A ∨ j ∈ c.val) →
      (∃ v ∈ F, j ∈ v.val) → insert c F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) →
      Q ((insert c F).image Subtype.val))
    (a b : ℕ)
    (eOld : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + scaleThreeLinkLayerSphereCount A j))) := by
  have hfull : (univ : Finset (LayerUpper A j)).Nonempty ↔ (A.filter (j < ·)).Nonempty :=
    ⟨fun ⟨c, _⟩ => ⟨c.val, c.prop⟩, fun ⟨c, hc⟩ => ⟨⟨c, hc⟩, Finset.mem_univ _⟩⟩
  have hCount : (if (univ : Finset (LayerUpper A j)).Nonempty
      then (layerKeptTriangles (univ : Finset (LayerUpper A j)) univ).card else 0) =
      scaleThreeLinkLayerSphereCount A j := by
    simp only [hfull, layerKeptTriangles_univ_card hj, scaleThreeLinkLayerSphereCount, hj, not_false_eq_true, true_and]
  rw [← hCount]
  exact scaleThreeLinkLayer_mixedWedge_restricted A hj univ univ Q hLower
    (fun {_ _} hp hc => hInsert hp (Or.inl hc))
    (fun F c hp _ => hInsert hp (Or.inr (Finset.mem_insert_self _ _)))
    (fun _ _ _ _ => Finset.mem_univ _) (fun _ _ _ _ => Finset.mem_univ _)
    (fun T _ c _ => hSmall _ (layerTetrahedron_card hj T c).le (layerTetrahedron_outside hj T c))
    a b eOld

private theorem scaleThreeLinkLayer_mixedWedge_onFaces (A : Finset α) {j : α} (hj : j ∉ A)
    (Q : Finset (Finset α) → Prop)
    (hLower : ∀ ⦃F T⦄, Q F → T ⊆ F → Q T)
    (hSmall : ∀ F, F.card ≤ 4 → Q F)
    (hNew : ∀ F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j),
      (∃ v ∈ F, j ∈ v.val) → Q (F.image Subtype.val))
    (a b : ℕ)
    (eOld : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + scaleThreeLinkLayerSphereCount A j))) :=
  scaleThreeLinkLayer_mixedWedge_onFaces_of_insert A hj Q hLower
    (fun F hF _ => hSmall _ (Finset.card_image_le.trans hF))
    (fun {_ _} _ _ h hF => by
      obtain ⟨v, hv, hjv⟩ := h
      exact hNew _ hF ⟨v, Finset.mem_insert_of_mem hv, hjv⟩)
    a b eOld

/-- Adding the `j` layer to a translated link keeps the six-sphere summands
and adds the counted three-sphere summands. -/
theorem scaleThreeLinkLayer_mixedWedge (A : Finset α) {j : α} (hj : j ∉ A) (a b : ℕ)
    (eOld : geometricRealization (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + scaleThreeLinkLayerSphereCount A j))) := by
  let eTrue {D : Set (Finset α)} : geometricRealization (scaleThreeRipsComplex D) ≃ₜ
      realizationOnFaces (scaleThreeRipsComplex D) (fun _ => True) :=
    ⟨⟨fun x => ⟨x, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
      continuous_id.subtype_mk _, continuous_subtype_val⟩
  obtain ⟨e⟩ := scaleThreeLinkLayer_mixedWedge_onFaces A hj (fun _ => True)
    (fun {_ _} _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial) a b
    (eTrue.symm.toHomotopyEquiv.trans eOld)
  exact ⟨eTrue.toHomotopyEquiv.trans e⟩

/-- The deletion shell of a translated link, before any outside coordinate
has entered the filtration. -/
def scaleThreeLinkDeletionShell {β : Type*} [DecidableEq β] (A : Finset β) : Set (Finset β) :=
  {F | F ⊆ A ∧ F.Nonempty ∧ F.card ≤ 3}

/-- The total number of three-spheres added by the outside coordinates. -/
def scaleThreeTranslatedLinkSphereCount {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ∑ j : Fin n, scaleThreeLinkLayerSphereCount A j

private theorem scaleThreeTranslatedLink_mixedWedge_of_layerSteps {n : ℕ}
    (A : Finset (Fin n)) (Q : Finset (Finset (Fin n)) → Prop)
    (layerCount : Fin n → ℕ) (hZero : ∀ j ∈ A, layerCount j = 0)
    (a : ℕ)
    (hLayer : ∀ j ∉ A, ∀ b : ℕ,
      (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
          PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) →
      Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
          PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 (b + layerCount j))))
    (eCore : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
        (fun F => Q (F.image Subtype.val)) ≃ₕ SphereBouquet 6 a) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (∑ j, layerCount j))) := by
  let count (k : ℕ) := ∑ j : Fin n, if j.val < k then layerCount j else 0
  have hCut (k : ℕ) (hk : k ≤ n) : Nonempty
      (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkCutoff A k))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
        PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 (count k))) := by
    induction k with
    | zero =>
      have hbase : scaleThreeLinkCutoff A 0 = scaleThreeLinkDeletionShell A := by
        ext F
        change (F ∈ scaleThreeTranslatedLink A ∧ _) ↔ _
        constructor
        · rintro ⟨h, hlt⟩
          rcases h with h | ⟨j, hj, P, _, rfl, _⟩
          · exact h
          · exact (Nat.not_lt_zero _ (hlt j (Finset.mem_insert_self _ _) hj)).elim
        · intro h
          exact ⟨Or.inl h, fun j hj hnot => (hnot (h.1 hj)).elim⟩
      have hzero : count 0 = 0 := by simp [count]
      rw [hbase, hzero]
      exact ⟨eCore.trans (pointedWedgeRightUnitHomeomorph (sphereBouquetBasepoint 6 a)).symm.toHomotopyEquiv⟩
    | succ k ih =>
      let j : Fin n := ⟨k, by omega⟩
      have hb : scaleThreeLinkBeforeLayer A j = scaleThreeLinkCutoff A k := rfl
      have ht : scaleThreeLinkThroughLayer A j = scaleThreeLinkCutoff A (k + 1) := by
        ext F
        change (F ∈ scaleThreeTranslatedLink A ∧ ∀ b ∈ F, b ∉ A → b.val ≤ k) ↔
          (F ∈ scaleThreeTranslatedLink A ∧ ∀ b ∈ F, b ∉ A → b.val < k + 1)
        simp
      have hCount : count (k + 1) = count k + layerCount j := by
        have hSum : (∑ i : Fin n, if i = j then layerCount j else 0) =
            layerCount j := by simp
        rw [← hSum]
        unfold count
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hij : i = j
        · subst i
          simp [j]
        · have hv : i.val ≠ k := fun he => hij (Fin.ext he)
          have he : i.val < k + 1 ↔ i.val < k := by omega
          simp [he, hij]
      obtain ⟨e⟩ := ih (by omega)
      rw [hCount, ← ht]
      by_cases hj : j ∈ A
      · have hskip : scaleThreeLinkThroughLayer A j = scaleThreeLinkBeforeLayer A j := by
          ext F
          constructor
          · intro hF
            exact ⟨hF.1, fun i hi hiA => (hF.2 i hi hiA).lt_of_ne (fun he => hiA (he.symm ▸ hj))⟩
          · exact fun h => scaleThree_layer_before_subset A j h
        rw [hskip, hb, hZero _ hj, Nat.add_zero]
        exact ⟨e⟩
      · rw [← hb] at e
        exact hLayer j hj (count k) e
  have ht : scaleThreeLinkCutoff A n = scaleThreeTranslatedLink A := by
    ext F
    exact ⟨And.left, fun h => ⟨h, fun j _ _ => j.isLt⟩⟩
  have hCount : count n = ∑ j, layerCount j := by simp [count]
  rw [← ht, ← hCount]
  exact hCut n le_rfl

private theorem scaleThreeTranslatedLink_mixedWedge_of_deletionShell_onFaces {n : ℕ}
    (A : Finset (Fin n)) (Q : Finset (Finset (Fin n)) → Prop)
    (hLower : ∀ ⦃F T⦄, Q F → T ⊆ F → Q T)
    (hSmall : ∀ F, F.card ≤ 4 → Q F)
    (hNew : ∀ j ∉ A, ∀ F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j),
      (∃ v ∈ F, j ∈ v.val) → Q (F.image Subtype.val))
    (a : ℕ)
    (eCore : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
        (fun F => Q (F.image Subtype.val)) ≃ₕ SphereBouquet 6 a) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A))
        (fun F => Q (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (scaleThreeTranslatedLinkSphereCount A))) :=
  scaleThreeTranslatedLink_mixedWedge_of_layerSteps A Q (scaleThreeLinkLayerSphereCount A)
    (fun j hj => by simp [scaleThreeLinkLayerSphereCount, hj]) a
    (fun j hj => scaleThreeLinkLayer_mixedWedge_onFaces A hj Q hLower hSmall (hNew j hj) a) eCore

/-- If the deletion shell has the homotopy type of a bouquet of six-spheres,
then the whole translated link is the wedge of that bouquet and the counted
three-sphere bouquet. -/
theorem scaleThreeTranslatedLink_mixedWedge_of_deletionShell {n : ℕ} (A : Finset (Fin n)) (a : ℕ)
    (eCore : geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)) ≃ₕ
      SphereBouquet 6 a) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeTranslatedLink A)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (scaleThreeTranslatedLinkSphereCount A))) := by
  let eTrue {D : Set (Finset (Fin n))} : geometricRealization (scaleThreeRipsComplex D) ≃ₜ
      realizationOnFaces (scaleThreeRipsComplex D) (fun _ => True) :=
    ⟨⟨fun x => ⟨x, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
      continuous_id.subtype_mk _, continuous_subtype_val⟩
  obtain ⟨e⟩ := scaleThreeTranslatedLink_mixedWedge_of_deletionShell_onFaces A (fun _ => True)
    (fun {_ _} _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) a
    (eTrue.symm.toHomotopyEquiv.trans eCore)
  exact ⟨eTrue.toHomotopyEquiv.trans e⟩


/-- The nonempty proper subsets of the three-set at the center of a
deletion-shell link. -/
private def tripleLinkCore (T : Finset α) : Set (Finset α) :=
  {Q | Q ⊆ T ∧ 0 < Q.card ∧ Q.card < T.card}

omit [Fintype α] [LinearOrder α] in
private theorem tripleLinkCore_card {T Q : Finset α} (hT : T.card = 3)
    (hQ : Q ∈ tripleLinkCore T) : Q.card = 1 ∨ Q.card = 2 := by
  have hp := hQ.2.1
  have hl := hQ.2.2
  omega

omit [Fintype α] in
private theorem tripleLinkCore_sdiff {T Q : Finset α} (hQ : Q ∈ tripleLinkCore T) :
    T \ Q ∈ tripleLinkCore T := by
  refine ⟨Finset.sdiff_subset, ?_, ?_⟩ <;> rw [Finset.card_sdiff_of_subset hQ.1]
  · exact Nat.sub_pos_of_lt hQ.2.2
  · exact Nat.sub_lt (hQ.2.1.trans hQ.2.2) hQ.2.1

omit [Fintype α] in
private theorem tripleLinkCore_pair_distance {T P Q : Finset α} (hT : T.card = 3)
    (hP : P ∈ tripleLinkCore T) (hQ : Q ∈ tripleLinkCore T) :
    (P ∆ Q).card ≤ 3 := by
  rw [← hT]
  exact Finset.card_le_card fun _ h => (Finset.mem_symmDiff.mp h).elim
    (fun h => hP.1 h.1) (fun h => hQ.1 h.1)

omit [Fintype α] in
private theorem tripleLinkCore_cross_distance_iff {T P Q : Finset α} {j : α} (hT : T.card = 3)
    (hj : j ∉ T) (hP : P ∈ tripleLinkCore T) (hQ : Q ∈ tripleLinkCore T) :
    (Q ∆ insert j P).card ≤ 3 ↔ P ≠ T \ Q := by
  rw [dist_insert_right _ _ (fun h => hj (hQ.1 h)) (fun h => hj (hP.1 h))]
  have hsub : Q ∆ P ⊆ T := fun _ h => (Finset.mem_symmDiff.mp h).elim
    (fun h => hQ.1 h.1) (fun h => hP.1 h.1)
  have he : Q ∆ P = T ↔ P = T \ Q := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · ext x
      have hh : x ∈ Q ∆ P ↔ x ∈ T := h ▸ Iff.rfl
      by_cases hx : x ∈ Q
      · have ht := hQ.1 hx
        have hnp : x ∉ P := ((Finset.mem_symmDiff.mp (hh.mpr ht)).resolve_right
          (fun h => h.2 hx)).2
        simp [hx, hnp]
      · constructor
        · intro hp
          exact Finset.mem_sdiff.mpr ⟨hP.1 hp, hx⟩
        · intro ht
          exact ((Finset.mem_symmDiff.mp (hh.mpr (Finset.mem_sdiff.mp ht).1)).resolve_left
            (fun h => hx h.1)).1
    · rw [h]
      ext x
      rw [Finset.mem_symmDiff, Finset.mem_sdiff]
      by_cases hx : x ∈ Q
      · simp [hx, hQ.1 hx]
      · simp [hx]
  refine ⟨fun hn hi => ?_, fun hn => ?_⟩
  · rw [he.mpr hi, hT] at hn
    omega
  · have hs : Q ∆ P ⊂ T := hsub.ssubset_of_ne (fun h => hn (he.mp h))
    have hc := Finset.card_lt_card hs
    omega

omit [Fintype α] in
private theorem tripleLinkCore_cross_layer_distance {T P Q : Finset α} {j k : α}
    (hj : j ∉ T) (hk : k ∉ T) (hjk : j ≠ k)
    (hP : P ∈ tripleLinkCore T) (hQ : Q ∈ tripleLinkCore T)
    (hd : (insert k Q ∆ insert j P).card ≤ 3) : (Q ∆ P).card ≤ 1 := by
  rw [dist_insert_insert _ _ (fun h => hj (hQ.1 h)) (fun h => hj (hP.1 h))
    (fun h => hk (hQ.1 h)) (fun h => hk (hP.1 h)) hjk] at hd
  omega

omit [Fintype α] in
private theorem tripleLinkCore_commonComplement {T : Finset α} {j : α}
    (hT : T.card = 3) (hj : j ∉ T) {C : Finset (Finset α)}
    (hC : ∀ P ∈ C, P ∈ tripleLinkCore T) {P : Finset α}
    (hP : P ∈ tripleLinkCore T) (hpC : P ∉ C) :
    ∃ Q ∈ tripleLinkCore T, ∀ R ∈ C, (Q ∆ insert j R).card ≤ 3 := by
  refine ⟨T \ P, tripleLinkCore_sdiff hP, fun R hR => ?_⟩
  apply (tripleLinkCore_cross_distance_iff hT hj (hC R hR) (tripleLinkCore_sdiff hP)).mpr
  have he : T \ (T \ P) = P := by
    ext x
    by_cases h : x ∈ P
    · simp [h, hP.1 h]
    · simp [h]
  rw [he]
  exact fun h => hpC (h ▸ hR)

omit [Fintype α] in
/-- A family of labels with a common old neighbor has such a neighbor
within the core. One can choose it adjacent to all common old neighbors. -/
private theorem tripleLinkCore_commonCone {T : Finset α} {j : α}
    (hT : T.card = 3) (hj : j ∉ T) {C : Finset (Finset α)} (hnC : C.Nonempty)
    (hC : ∀ P ∈ C, P ∈ tripleLinkCore T)
    (hCommon : ∃ Q ∈ tripleLinkCore T, ∀ P ∈ C, (Q ∆ insert j P).card ≤ 3) :
    ∃ R ∈ tripleLinkCore T, (∀ P ∈ C, (R ∆ insert j P).card ≤ 3) ∧
      ∀ k ∉ T, k ≠ j → ∀ Q ∈ tripleLinkCore T,
        (∀ P ∈ C, (insert k Q ∆ insert j P).card ≤ 3) →
        (R ∆ insert k Q).card ≤ 3 := by
  by_cases hs : ∃ P ∈ C, P.card = 1
  · obtain ⟨P, hpC, hp⟩ := hs
    by_cases hAll : ∀ U ∈ C, U.card = 2 → P ⊆ U
    · have hnot {U : Finset α} (hU : U ∈ tripleLinkCore T) (hPU : P ⊆ U ∨ U.card = 1) :
          U ≠ T \ P := by
        intro he
        rcases hPU with h | h
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
          exact (Finset.mem_sdiff.mp (he ▸ h hx)).2 hx
        · rw [he, Finset.card_sdiff_of_subset (hC P hpC).1, hT, hp] at h
          omega
      refine ⟨P, hC P hpC, fun U hu => ?_, ?_⟩
      · exact (tripleLinkCore_cross_distance_iff hT hj (hC U hu) (hC P hpC)).mpr
          (hnot (hC U hu) ((tripleLinkCore_card hT (hC U hu)).elim Or.inr
            (fun h => Or.inl (hAll U hu h))))
      · intro k hk hkj Q hQ hq
        have hd := tripleLinkCore_cross_layer_distance hj hk hkj.symm (hC P hpC) hQ (hq P hpC)
        refine (tripleLinkCore_cross_distance_iff hT hk hQ (hC P hpC)).mpr (hnot hQ ?_)
        rcases tripleLinkCore_card hT hQ with h1 | h2
        · exact Or.inr h1
        · left
          have hd' := dist_add_inter Q P
          have hle : (Q ∩ P).card ≤ P.card := Finset.card_le_card Finset.inter_subset_right
          have he : (Q ∩ P).card = P.card := by omega
          have hh := Finset.eq_of_subset_of_card_le Finset.inter_subset_right he.ge
          exact hh ▸ Finset.inter_subset_left
    · push Not at hAll
      obtain ⟨U, hu, hU2, hPU⟩ := hAll
      obtain ⟨R, hR, hRdist⟩ := hCommon
      refine ⟨R, hR, hRdist, ?_⟩
      intro k hk hkj Q hQ hq
      have hpdist := tripleLinkCore_cross_layer_distance hj hk hkj.symm (hC P hpC) hQ (hq P hpC)
      have hudist := tripleLinkCore_cross_layer_distance hj hk hkj.symm (hC U hu) hQ (hq U hu)
      have hp' := dist_add_inter Q P
      have hu' := dist_add_inter Q U
      have hP' : (Q ∩ P).card ≤ P.card := Finset.card_le_card Finset.inter_subset_right
      have hU' : (Q ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
      rcases tripleLinkCore_card hT hQ with h1 | h2
      · have hQP : Q = P := by
          have he : (Q ∩ P).card = P.card := by omega
          have hh := Finset.eq_of_subset_of_card_le Finset.inter_subset_right he.ge
          exact (Finset.eq_of_subset_of_card_le (hh ▸ Finset.inter_subset_left) (h1.trans hp.symm).le).symm
        subst Q
        have he : (P ∩ U).card = P.card := by omega
        have hh := Finset.eq_of_subset_of_card_le Finset.inter_subset_left he.ge
        exact (hPU (hh ▸ Finset.inter_subset_right)).elim
      · have hQU : Q = U := by
          have he : (Q ∩ U).card = U.card := by omega
          have hh := Finset.eq_of_subset_of_card_le Finset.inter_subset_right he.ge
          exact (Finset.eq_of_subset_of_card_le (hh ▸ Finset.inter_subset_left) (h2.trans hU2.symm).le).symm
        subst Q
        have he : (U ∩ P).card = P.card := by omega
        have hh := Finset.eq_of_subset_of_card_le Finset.inter_subset_right he.ge
        exact (hPU (hh ▸ Finset.inter_subset_left)).elim
  · obtain ⟨P, hpC⟩ := hnC
    have hc2 {Q : Finset α} (hq : Q ∈ C) : Q.card = 2 :=
      (tripleLinkCore_card hT (hC Q hq)).resolve_left (fun h => hs ⟨Q, hq, h⟩)
    have hnot {Q : Finset α} (hQ : Q ∈ tripleLinkCore T) (hQP : Q.card = 2 ∨ Q ⊆ P) :
        Q ≠ T \ P := by
      intro he
      rcases hQP with h | h
      · rw [he, Finset.card_sdiff_of_subset (hC P hpC).1, hT, hc2 hpC] at h
        omega
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hQ.2.1
        exact (Finset.mem_sdiff.mp (he ▸ hx)).2 (h hx)
    refine ⟨P, hC P hpC, fun Q hq => ?_, ?_⟩
    · exact (tripleLinkCore_cross_distance_iff hT hj (hC Q hq) (hC P hpC)).mpr
        (hnot (hC Q hq) (Or.inl (hc2 hq)))
    · intro k hk hkj Q hQ hq
      have hd := tripleLinkCore_cross_layer_distance hj hk hkj.symm (hC P hpC) hQ (hq P hpC)
      refine (tripleLinkCore_cross_distance_iff hT hk hQ (hC P hpC)).mpr (hnot hQ ?_)
      rcases tripleLinkCore_card hT hQ with h1 | h2
      · right
        have hb := dist_add_inter Q P
        have he : (Q ∩ P).card = Q.card := by have := hc2 hpC; omega
        have hh := Finset.eq_of_subset_of_card_le Finset.inter_subset_left he.ge
        exact hh ▸ Finset.inter_subset_right
      · exact Or.inl h2

/-- For a shell three-set, translation excludes the old empty vertex and
restricts every coordinate to the ground set of the shell. -/
def scaleThreeShellTripleLink {β : Type*} [LinearOrder β] (A T : Finset β) : Set (Finset β) :=
  {F | F ∈ scaleThreeTranslatedLink T ∧ F ⊆ A ∧ F ≠ T}

/-- The shell three-set link before its outside-coordinate layer `j`. -/
def scaleThreeShellTripleLinkBefore {β : Type*} [LinearOrder β] (A T : Finset β) (j : β) :
    Set (Finset β) :=
  {F | F ∈ scaleThreeShellTripleLink A T ∧ ∀ k ∈ F, k ∉ T → k < j}

/-- The shell three-set link through its outside-coordinate layer `j`. -/
def scaleThreeShellTripleLinkThrough {β : Type*} [LinearOrder β] (A T : Finset β) (j : β) :
    Set (Finset β) :=
  {F | F ∈ scaleThreeShellTripleLink A T ∧ ∀ k ∈ F, k ∉ T → k ≤ j}

omit [Fintype α] in
private theorem tripleLinkCore_mem_before {T Q : Finset α} (hTA : T ⊆ A) (hT : T.card = 3)
    (hQ : Q ∈ tripleLinkCore T) : Q ∈ scaleThreeShellTripleLinkBefore A T j :=
  ⟨⟨Or.inl ⟨hQ.1, Finset.card_pos.mp hQ.2.1, hQ.2.2.le.trans hT.le⟩,
    hQ.1.trans hTA, fun he => (lt_irrefl _) (by simpa only [he] using hQ.2.2)⟩,
    fun k hk hkn => (hkn (hQ.1 hk)).elim⟩

omit [Fintype α] in
private theorem tripleLink_shape {T F : Finset α} (hT : T.card = 3)
    (hF : F ∈ scaleThreeShellTripleLink A T) :
    F ∈ tripleLinkCore T ∨ ∃ k ∈ A, k ∉ T ∧ ∃ P ∈ tripleLinkCore T, F = insert k P := by
  rcases hF.1 with h | ⟨k, hk, P, hP, he, hsize⟩
  · exact Or.inl ⟨h.1, Finset.card_pos.mpr h.2.1, Finset.card_lt_card (h.1.ssubset_of_ne hF.2.2)⟩
  · refine Or.inr ⟨k, hF.2.1 (he.symm ▸ Finset.mem_insert_self _ _), hk, P, ⟨hP, ?_, ?_⟩, he⟩
    all_goals rcases hsize with h2 | ⟨a, _, _, rfl⟩
    · omega
    · simp
    · omega
    · simp [hT]

omit [Fintype α] in
private theorem tripleLinkThrough_new_shape {T F : Finset α} (hT : T.card = 3) (hj : j ∉ T)
    (hF : F ∈ scaleThreeShellTripleLinkThrough A T j) (hn : F ∉ scaleThreeShellTripleLinkBefore A T j) :
    F.erase j ∈ tripleLinkCore T ∧ F = insert j (F.erase j) := by
  have hmem : j ∈ F := by
    by_contra h
    exact hn ⟨hF.1, fun k hk hkt => (hF.2 k hk hkt).lt_of_ne (fun he => h (he ▸ hk))⟩
  rcases tripleLink_shape hT hF.1 with h | ⟨k, hk, hkT, P, hP, he⟩
  · exact (hj (h.1 hmem)).elim
  · have hjk : j = k := (Finset.mem_insert.mp (he ▸ hmem)).resolve_right (fun h => hj (hP.1 h))
    subst k
    exact ⟨by rw [he, Finset.erase_insert (fun h => hj (hP.1 h))]; exact hP,
      (Finset.insert_erase hmem).symm⟩

omit [Fintype α] in
private theorem tripleLinkBefore_subset_through (A T : Finset α) (j : α) :
    scaleThreeShellTripleLinkBefore A T j ⊆ scaleThreeShellTripleLinkThrough A T j :=
  fun _ h => ⟨h.1, fun k hk hkn => (h.2 k hk hkn).le⟩

private abbrev TripleLayerVertices (A T : Finset α) (j : α) := ↥(scaleThreeShellTripleLinkThrough A T j)

/-- Faces in the star cluster of the preceding shell three-set link layer. -/
def scaleThreeShellTripleLinkLayerStar (A T : Finset α) (j : α) :
    Finset (scaleThreeShellTripleLinkThrough A T j) → Prop :=
  starClusterFace (scaleThreeRipsGraph (scaleThreeShellTripleLinkThrough A T j))
    {v | v.val ∈ scaleThreeShellTripleLinkBefore A T j}

omit [Fintype α] in
private theorem tripleLayer_common_center {T : Finset α} (hT : T.card = 3) (hj : j ∉ T)
    {C : Finset (Finset α)} (hnC : C.Nonempty) (hC : ∀ P ∈ C, P ∈ tripleLinkCore T)
    (hCommon : ∃ Q ∈ scaleThreeShellTripleLinkBefore A T j, ∀ P ∈ C, (Q ∆ insert j P).card ≤ 3) :
    ∃ R ∈ tripleLinkCore T, (∀ P ∈ C, (R ∆ insert j P).card ≤ 3) ∧
      ∀ Q ∈ scaleThreeShellTripleLinkBefore A T j, (∀ P ∈ C, (Q ∆ insert j P).card ≤ 3) →
        (R ∆ Q).card ≤ 3 := by
  have hOuter {Q : Finset α} {k : α} (hQ : insert k Q ∈ scaleThreeShellTripleLinkBefore A T j)
      (hk : k ∉ T) (hQ' : Q ∈ tripleLinkCore T) :
      k ≠ j ∧ ((∀ P ∈ C, (insert k Q ∆ insert j P).card ≤ 3) →
        ∀ P ∈ C, (Q ∆ insert j P).card ≤ 3) := by
    have hkj := (hQ.2 k (Finset.mem_insert_self _ _) hk).ne
    refine ⟨hkj, fun h P hp => ?_⟩
    rw [dist_insert_right _ _ (fun h => hj (hQ'.1 h)) (fun h => hj ((hC P hp).1 h))]
    have hd := tripleLinkCore_cross_layer_distance hj hk hkj.symm (hC P hp) hQ' (h P hp)
    omega
  have hCore : ∃ Q ∈ tripleLinkCore T, ∀ P ∈ C, (Q ∆ insert j P).card ≤ 3 := by
    obtain ⟨Q, hQ, hd⟩ := hCommon
    rcases tripleLink_shape hT hQ.1 with h | ⟨k, _, hk, P, hP, rfl⟩
    · exact ⟨Q, h, hd⟩
    · exact ⟨P, hP, (hOuter hQ hk hP).2 hd⟩
  obtain ⟨R, hR, hRd, hRold⟩ := tripleLinkCore_commonCone hT hj hnC hC hCore
  refine ⟨R, hR, hRd, ?_⟩
  intro Q hQ hd
  rcases tripleLink_shape hT hQ.1 with h | ⟨k, _, hk, P, hP, rfl⟩
  · exact tripleLinkCore_pair_distance hT hR h
  · exact hRold k hk (hOuter hQ hk hP).1 P hP hd

private def scaleThreeShellTripleLinkLayer_graphIso (A T : Finset α) (j : α) :
    let E := scaleThreeShellTripleLinkBefore A T j
    let D := scaleThreeShellTripleLinkThrough A T j
    (scaleThreeRipsGraph D).induce {v | v.val ∈ E} ≃g scaleThreeRipsGraph E := by
  let E := scaleThreeShellTripleLinkBefore A T j
  let D := scaleThreeShellTripleLinkThrough A T j
  let O : Set D := {v | v.val ∈ E}
  let e : O ≃ E := ⟨fun v => ⟨v.val.val, v.prop⟩,
    fun v => ⟨⟨v.val, tripleLinkBefore_subset_through A T j v.prop⟩, v.prop⟩,
    fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, ?_⟩
  intro u v
  change (_ ≠ _ ∧ (u.val.val ∆ v.val.val).card ≤ 3) ↔
    (u.val ≠ v.val ∧ (u.val.val ∆ v.val.val).card ≤ 3)
  exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))

omit [Fintype α] in
private theorem scaleThreeShellTripleLinkLayer_centers {T : Finset α}
    (hTA : T ⊆ A) (hT : T.card = 3) (hj : j ∉ T) :
    let E := scaleThreeShellTripleLinkBefore A T j
    let D := scaleThreeShellTripleLinkThrough A T j
    let G := scaleThreeRipsGraph D
    let O : Set D := {v | v.val ∈ E}
    ∀ U : Finset D, U.Nonempty → (∀ v ∈ U, v ∉ O) → starClusterFace G O U →
      ∃ c ∈ O, G.IsClique (insert c U : Finset D) ∧
        ∀ v ∈ O, G.IsClique (insert v U : Finset D) → v = c ∨ G.Adj c v := by
  let E := scaleThreeShellTripleLinkBefore A T j
  let D := scaleThreeShellTripleLinkThrough A T j
  let G := scaleThreeRipsGraph D
  let O : Set D := {v | v.val ∈ E}
  change ∀ U : Finset D, U.Nonempty → (∀ v ∈ U, v ∉ O) → starClusterFace G O U →
    ∃ c ∈ O, G.IsClique (insert c U : Finset D) ∧
      ∀ v ∈ O, G.IsClique (insert v U : Finset D) → v = c ∨ G.Adj c v
  intro U hU hUout hstar
  let P (v : D) := v.val.erase j
  let C := U.image P
  have hv (v : D) (hv : v ∈ U) : P v ∈ tripleLinkCore T ∧ v.val = insert j (P v) :=
    tripleLinkThrough_new_shape hT hj v.prop (hUout v hv)
  have hC (Q : Finset α) (hQ : Q ∈ C) : Q ∈ tripleLinkCore T := by
    obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp hQ
    exact (hv v hvU).1
  have hOldDist (o : D) (ho : o ∈ O) (hc : G.IsClique (insert o U : Finset D)) :
      ∀ P ∈ C, (o.val ∆ insert j P).card ≤ 3 := by
    intro Q hQ
    obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp hQ
    rw [← (hv v hvU).2]
    exact (hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvU)
      (fun h => hUout v hvU (h ▸ ho))).2
  obtain ⟨o, ho, hc⟩ := hstar
  obtain ⟨r, hr, hR, hRold⟩ := tripleLayer_common_center hT hj (hU.image P) hC
    ⟨o.val, ho, hOldDist o ho hc⟩
  have hrE : r ∈ E := tripleLinkCore_mem_before hTA hT hr
  let w : D := ⟨r, tripleLinkBefore_subset_through A T j hrE⟩
  have hwO : w ∈ O := hrE
  refine ⟨w, hwO, ?_, ?_⟩
  · rw [Finset.coe_insert, G.isClique_insert]
    refine ⟨hc.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)), fun v hvU hn => ⟨hn, ?_⟩⟩
    change (r ∆ v.val).card ≤ 3
    rw [(hv v hvU).2]
    exact hR (P v) (Finset.mem_image_of_mem _ hvU)
  · intro v hvO hvU
    by_cases he : v = w
    · exact Or.inl he
    · exact Or.inr ⟨fun h => he h.symm, hRold v.val hvO (hOldDist v hvO hvU)⟩

/-- The old-vertex star cluster in a shell three-set link layer has
the homotopy type of the preceding layer. -/
theorem scaleThreeShellTripleLinkLayer_starClusterEquiv {T : Finset α}
    (hTA : T ⊆ A) (hT : T.card = 3) (hj : j ∉ T) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j))
        (scaleThreeShellTripleLinkLayerStar A T j) ≃ₕ
      geometricRealization (scaleThreeRipsComplex (scaleThreeShellTripleLinkBefore A T j))) := by
  obtain ⟨e⟩ := starClusterRealizationEquiv (scaleThreeShellTripleLinkLayer_centers hTA hT hj)
  exact ⟨e.trans (realizationHomotopyEquivOfIso (cliqueComplexIsoOfGraphIso
    (scaleThreeShellTripleLinkLayer_graphIso A T j)))⟩

private theorem tripleLinkCore_toFinset_card {T : Finset α} (hT : T.card = 3) :
    (tripleLinkCore T).toFinset.card = 6 := by
  have he : (tripleLinkCore T).toFinset = (T.powerset.erase ∅).erase T := by
    ext Q
    simp only [Set.mem_toFinset, Finset.mem_erase, Finset.mem_powerset]
    change Q ⊆ T ∧ 0 < Q.card ∧ Q.card < T.card ↔ Q ≠ T ∧ Q ≠ ∅ ∧ Q ⊆ T
    refine ⟨fun h => ⟨?_, Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h.2.1), h.1⟩,
      fun h => ⟨h.2.2, Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h.2.1),
        Finset.card_lt_card (h.2.2.ssubset_of_ne h.1)⟩⟩
    intro he
    exact (lt_irrefl _) (by simpa only [he] using h.2.2)
  rw [he, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_powerset, hT]
  · decide
  · exact Finset.mem_powerset.mpr (Finset.empty_subset _)
  · exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)),
      Finset.mem_powerset.mpr Finset.Subset.rfl⟩

private abbrev tripleLayerLabels (F : Finset (TripleLayerVertices A T j)) : Finset (Finset α) :=
  F.image fun v => v.val.erase j

private theorem tripleLayerLabels_eq_core_of_nonstar {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3)
    (hj : j ∉ T) {F : Finset (TripleLayerVertices A T j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j))
    (hno : ¬ scaleThreeShellTripleLinkLayerStar A T j F) :
    (∀ v ∈ F, v.val ∉ scaleThreeShellTripleLinkBefore A T j) ∧
      tripleLayerLabels F = (tripleLinkCore T).toFinset := by
  have hnew (v : TripleLayerVertices A T j) (hv : v ∈ F)
      (hold : v.val ∈ scaleThreeShellTripleLinkBefore A T j) : False :=
    hno ⟨v, hold, by simpa only [Finset.insert_eq_of_mem hv] using hF.2⟩
  refine ⟨hnew, Finset.Subset.antisymm ?_ ?_⟩
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
    exact Set.mem_toFinset.mpr (tripleLinkThrough_new_shape hT hj v.prop (hnew v hv)).1
  · intro P hP
    by_contra hn
    obtain ⟨R, hR, hd⟩ := tripleLinkCore_commonComplement hT hj
      (C := tripleLayerLabels F) (fun _ h => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (tripleLinkThrough_new_shape hT hj v.prop (hnew v hv)).1)
      (Set.mem_toFinset.mp hP) hn
    let G := scaleThreeRipsGraph (scaleThreeShellTripleLinkThrough A T j)
    have hRE : R ∈ scaleThreeShellTripleLinkBefore A T j := tripleLinkCore_mem_before hTA hT hR
    let v : TripleLayerVertices A T j := ⟨R, tripleLinkBefore_subset_through A T j hRE⟩
    apply hno
    refine ⟨v, hRE, ?_⟩
    change G.IsClique ((insert v F : Finset (TripleLayerVertices A T j)) : Set _)
    rw [Finset.coe_insert, G.isClique_insert]
    refine ⟨hF.2, fun w hw he => ⟨he, ?_⟩⟩
    change (R ∆ w.val).card ≤ 3
    rw [(tripleLinkThrough_new_shape hT hj w.prop (hnew w hw)).2]
    exact hd _ (Finset.mem_image_of_mem _ hw)

private theorem tripleLayerNonstar_eq_and_card {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3) (hj : j ∉ T)
    {F S : Finset (TripleLayerVertices A T j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j))
    (hS : S ∈ scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j))
    (hf : ¬ scaleThreeShellTripleLinkLayerStar A T j F)
    (hs : ¬ scaleThreeShellTripleLinkLayerStar A T j S) : F = S ∧ F.card = 6 := by
  obtain ⟨hfnew, hfAll⟩ := tripleLayerLabels_eq_core_of_nonstar hTA hT hj hF hf
  obtain ⟨hsnew, hsAll⟩ := tripleLayerLabels_eq_core_of_nonstar hTA hT hj hS hs
  have hsub {F S : Finset (TripleLayerVertices A T j)} (hF' : ∀ v ∈ F, v.val ∉ scaleThreeShellTripleLinkBefore A T j)
      (hS' : ∀ v ∈ S, v.val ∉ scaleThreeShellTripleLinkBefore A T j)
      (hEq : tripleLayerLabels F = tripleLayerLabels S) : F ⊆ S := by
    intro v hv
    have hmem : v.val.erase j ∈ tripleLayerLabels F := Finset.mem_image_of_mem _ hv
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (hEq ▸ hmem)
    have hvw : v = w := Subtype.ext
      ((tripleLinkThrough_new_shape hT hj v.prop (hF' v hv)).2.trans (by
        rw [← he, ← (tripleLinkThrough_new_shape hT hj w.prop (hS' w hw)).2]))
    exact hvw.symm ▸ hw
  have hEq := hfAll.trans hsAll.symm
  refine ⟨Finset.Subset.antisymm (hsub hfnew hsnew hEq) (hsub hsnew hfnew hEq.symm), ?_⟩
  rw [← tripleLinkCore_toFinset_card hT, ← hfAll, tripleLayerLabels, Finset.card_image_of_injOn]
  intro v hv w hw he
  change v.val.erase j = w.val.erase j at he
  exact Subtype.ext ((tripleLinkThrough_new_shape hT hj v.prop (hfnew v hv)).2.trans (by
    rw [he, ← (tripleLinkThrough_new_shape hT hj w.prop (hfnew w hw)).2]))

/-- A shell three-set link layer has at most one face outside the old star
cluster. When present it is a five-simplex with its entire boundary in the
star cluster. -/
theorem scaleThreeShellTripleLinkLayer_nonstar_facet {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3)
    (hj : j ∉ T) {F : Finset (TripleLayerVertices A T j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j))
    (hf : ¬ scaleThreeShellTripleLinkLayerStar A T j F) :
    F.card = 6 ∧ ∀ S ∈ scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j),
      ¬ scaleThreeShellTripleLinkLayerStar A T j S → S = F :=
  ⟨(tripleLayerNonstar_eq_and_card hTA hT hj hF hF hf hf).2,
    fun _ hS hs => (tripleLayerNonstar_eq_and_card hTA hT hj hS hF hs hf).1⟩

set_option maxHeartbeats 600000 in
/-- A shell three-set link layer changes the model by one five-sphere
precisely when its complementary five-simplex is present. -/
theorem scaleThreeShellTripleLinkLayer_bouquet {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3)
    (hj : j ∉ T) (b : ℕ)
    (eOld : geometricRealization (scaleThreeRipsComplex (scaleThreeShellTripleLinkBefore A T j)) ≃ₕ
      SphereBouquet 5 b) :
    let K := scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j)
    let P := scaleThreeShellTripleLinkLayerStar A T j
    Nonempty (geometricRealization K ≃ₕ
      SphereBouquet 5 (b + if ∃ F ∈ K, ¬ P F then 1 else 0)) := by
  let K := scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j)
  let P := scaleThreeShellTripleLinkLayerStar A T j
  change Nonempty (geometricRealization K ≃ₕ SphereBouquet 5 (b + if ∃ F ∈ K, ¬ P F then 1 else 0))
  have hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T := by
    rintro F T _ ⟨v, hv, hc⟩ ht _
    exact ⟨v, hv, hc.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert _ ht))⟩
  obtain ⟨eCore⟩ := scaleThreeShellTripleLinkLayer_starClusterEquiv hTA hT hj
  let eBase : realizationOnFaces K P ≃ₕ SphereBouquet 5 b := eCore.trans eOld
  by_cases hn : ∃ F ∈ K, ¬ P F
  · obtain ⟨F, hF, hf⟩ := hn
    obtain ⟨hCard, hUnique⟩ := scaleThreeShellTripleLinkLayer_nonstar_facet hTA hT hj hF hf
    have hBoundary (S : Finset (TripleLayerVertices A T j)) (hs : S ⊂ F) (hsn : S.Nonempty) : P S := by
      by_contra hno
      exact hs.ne (hUnique S ((K.isRelLowerSet_faces hF).2 hs.le hsn) hno)
    let Q := ({F} : Finset (Finset (TripleLayerVertices A T j)))
    have hAll (x : geometricRealization K) : P x.val.weights.support ∨
        ∃ U ∈ Q, x.val.weights.support ⊆ U := by
      by_cases hp : P x.val.weights.support
      · exact Or.inl hp
      · exact Or.inr ⟨F, Finset.mem_singleton_self _, (hUnique _ x.prop hp).le⟩
    let e : geometricRealization K ≃ₜ realizationOnFaces K (fun S => P S ∨ ∃ U ∈ Q, S ⊆ U) :=
      ⟨⟨fun x => ⟨x, hAll x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
        continuous_id.subtype_mk _, continuous_subtype_val⟩
    have hBase := eBase.trans (pointedWedgeUnitHomeomorph (sphereBouquetBasepoint 5 b)).symm.toHomotopyEquiv
    obtain ⟨eWedge⟩ := realizationFacetFamilyAttachmentWedgeEquiv K P hP
      (show 4 < 5 by decide) 0 b hBase Q (fun U hu => by
        have he : U = F := Finset.mem_singleton.mp hu
        subst U
        exact ⟨hF, hCard, hf, hBoundary⟩)
    rw [ite_eq_left ⟨F, hF, hf⟩]
    rw [show Q.card = 1 from Finset.card_singleton F] at eWedge
    exact ⟨e.toHomotopyEquiv.trans
      (eWedge.trans (pointedWedgeUnitHomeomorph (sphereBouquetBasepoint 5 (b + 1))).toHomotopyEquiv)⟩
  · have hAll (x : geometricRealization K) : P x.val.weights.support := by
      by_contra he
      exact hn ⟨_, x.prop, he⟩
    let e : geometricRealization K ≃ₜ realizationOnFaces K P :=
      ⟨⟨fun x => ⟨x, hAll x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
        continuous_id.subtype_mk _, continuous_subtype_val⟩
    rw [ite_eq_right hn, Nat.add_zero]
    exact ⟨e.toHomotopyEquiv.trans eBase⟩

/-- The extra five-simplex appears exactly at a coordinate below all
members of the shell three-set. -/
theorem scaleThreeShellTripleLinkLayer_hasNonstar_iff {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3)
    (hj : j ∉ T) :
    (∃ F ∈ scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j),
      ¬ scaleThreeShellTripleLinkLayerStar A T j F) ↔ j ∈ A ∧ ∀ t ∈ T, j < t := by
  constructor
  · rintro ⟨F, hF, hf⟩
    obtain ⟨hNew, hAll⟩ := tripleLayerLabels_eq_core_of_nonstar hTA hT hj hF hf
    obtain ⟨v, hv⟩ := hF.1
    have hjv : j ∈ v.val := (tripleLinkThrough_new_shape hT hj v.prop (hNew v hv)).2.symm ▸
      Finset.mem_insert_self _ _
    refine ⟨v.prop.1.2.1 hjv, fun t ht => ?_⟩
    have hCore : {t} ∈ tripleLinkCore T := by
      exact ⟨Finset.singleton_subset_iff.mpr ht, by simp, by simp [hT]⟩
    have hm : {t} ∈ tripleLayerLabels F := hAll.symm ▸ Set.mem_toFinset.mpr hCore
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hm
    have hjw : j ∈ w.val := (tripleLinkThrough_new_shape hT hj w.prop (hNew w hw)).2.symm ▸
      Finset.mem_insert_self _ _
    rcases w.prop.1.1 with h | ⟨k, hk, P, hP, hEq, hsize⟩
    · exact (hj (h.1 hjw)).elim
    · have hkj := (Finset.mem_insert.mp (hEq ▸ hjw)).resolve_right (fun h => hj (hP h))
      subst k
      change w.val.erase j = {t} at he
      rw [hEq, Finset.erase_insert (fun h => hj (hP h))] at he
      rcases hsize with h | ⟨u, _, hu, rfl⟩
      · simp [he] at h
      · exact Finset.singleton_inj.mp he ▸ hu
  · rintro ⟨hjA, hlt⟩
    let D := scaleThreeShellTripleLinkThrough A T j
    let label (P : (tripleLinkCore T).toFinset) : D := by
      have hP := Set.mem_toFinset.mp P.prop
      have hs : P.val.card = 2 ∨ ∃ a ∈ T, j < a ∧ P.val = {a} := by
        rcases tripleLinkCore_card hT hP with h1 | h2
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
          have hxT := hP.1 (hx.symm ▸ Finset.mem_singleton_self x)
          exact Or.inr ⟨x, hxT, hlt x hxT, hx⟩
        · exact Or.inl h2
      refine ⟨insert j P.val, ⟨⟨Or.inr ⟨j, hj, P.val, hP.1, rfl, hs⟩, ?_, ?_⟩, ?_⟩⟩
      · exact Finset.insert_subset hjA (hP.1.trans hTA)
      · intro he
        exact hj (he ▸ Finset.mem_insert_self _ _)
      · intro k hk hkT
        exact ((Finset.mem_insert.mp hk).resolve_right (fun h => hkT (hP.1 h))).le
    have hLabel (P : (tripleLinkCore T).toFinset) : (label P).val = insert j P.val := rfl
    let F : Finset D := (tripleLinkCore T).toFinset.attach.image label
    have hfn : F.Nonempty := by
      apply Finset.Nonempty.image
      rw [← Finset.card_pos, Finset.card_attach, tripleLinkCore_toFinset_card hT]
      decide
    have hF : F ∈ scaleThreeRipsComplex D := by
      refine ⟨hfn, ?_⟩
      intro v hv w hw he
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hw
      have hp := Set.mem_toFinset.mp P.prop
      have hq := Set.mem_toFinset.mp Q.prop
      refine ⟨he, ?_⟩
      rw [hLabel, hLabel, ← scaleThree_layer_dist_erase (Finset.mem_insert_self j P.val)
        (Finset.mem_insert_self j Q.val), Finset.erase_insert (fun h => hj (hp.1 h)),
        Finset.erase_insert (fun h => hj (hq.1 h))]
      exact tripleLinkCore_pair_distance hT hp hq
    refine ⟨F, hF, ?_⟩
    rintro ⟨v, hv, hc⟩
    have hout (w : D) (hw : w ∈ F) : w.val ∉ scaleThreeShellTripleLinkBefore A T j := by
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hw
      intro hh
      exact (lt_irrefl _) (hh.2 j (Finset.mem_insert_self _ _) hj)
    have hall (P : Finset α) (hP : P ∈ tripleLinkCore T) : (v.val ∆ insert j P).card ≤ 3 := by
      let p : (tripleLinkCore T).toFinset := ⟨P, Set.mem_toFinset.mpr hP⟩
      have hm : label p ∈ F := Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, rfl⟩
      have hne : v ≠ label p := fun h => hout _ hm (h ▸ hv)
      exact (hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hm) hne).2
    have hn : (tripleLinkCore T).toFinset.Nonempty := by
      rw [← Finset.card_pos, tripleLinkCore_toFinset_card hT]
      decide
    obtain ⟨R, hR, hRd, _⟩ := tripleLayer_common_center hT hj hn
      (fun _ h => Set.mem_toFinset.mp h) ⟨v.val, hv, fun _ h => hall _ (Set.mem_toFinset.mp h)⟩
    exact (tripleLinkCore_cross_distance_iff hT hj (tripleLinkCore_sdiff hR) hR).mp
      (hRd _ (Set.mem_toFinset.mpr (tripleLinkCore_sdiff hR))) rfl

private def scaleThreeShellSixFacet {β : Type*} [DecidableEq β] (T : Finset β) (j : β) :
    Finset (Finset β) :=
  ((T.powerset.erase ∅).erase T).image (insert j)

private def scaleThreeShellMarker {β : Type*} [DecidableEq β] (T : Finset β) (j : β) :
    Finset (Finset β) :=
  insert ∅ (insert T (scaleThreeShellSixFacet T j))

private theorem mem_scaleThreeShellSixFacet {β : Type*} [DecidableEq β] {T F : Finset β} {j : β} :
    F ∈ scaleThreeShellSixFacet T j ↔ ∃ P ⊆ T, P.Nonempty ∧ P ≠ T ∧ F = insert j P := by
  simp only [scaleThreeShellSixFacet, Finset.mem_image, Finset.mem_erase, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨P, ⟨hPT, hP0, hPsub⟩, rfl⟩
    exact ⟨P, hPsub, hP0, hPT, rfl⟩
  · rintro ⟨P, hPsub, hP0, hPT, rfl⟩
    exact ⟨P, ⟨hPT, hP0, hPsub⟩, rfl⟩

private theorem scaleThreeShellMarker_template_diameter :
    ∀ i : Fin 4, ∀ p ∈ scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase i) i,
      ∀ q ∈ scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase i) i,
        (p ∆ q).card ≤ 3 := by decide +kernel

private theorem scaleThreeShellMarker_template_far :
    ∀ i : Fin 4, ∀ p : Finset (Fin 4), ∃ q ∈ scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase i) i,
      (if p ∈ scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase i) i then 3 else 4) ≤
        (p ∆ q).card := by decide +kernel

private theorem scaleThreeShellMarker_image {β : Type*} [DecidableEq β]
    (e : Fin 4 ↪ β) (i : Fin 4) :
    (scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase i) i).image (fun F => F.map e) =
      scaleThreeShellMarker (((Finset.univ : Finset (Fin 4)).erase i).map e) (e i) := by
  rw [scaleThreeShellMarker, scaleThreeShellMarker, Finset.image_insert, Finset.image_insert, Finset.map_empty]
  congr 2
  ext F
  simp only [Finset.mem_image, mem_scaleThreeShellSixFacet]
  constructor
  · rintro ⟨S, ⟨P, hP, hPn, hPT, rfl⟩, rfl⟩
    exact ⟨P.map e, Finset.map_subset_map.mpr hP, hPn.map, fun he => hPT (Finset.map_injective _ he),
      Finset.map_insert _ _ _⟩
  · rintro ⟨Q, hQ, hQn, hQT, rfl⟩
    obtain ⟨P, hP, rfl⟩ := Finset.subset_map_iff.mp hQ
    exact ⟨insert i P, ⟨P, hP, Finset.map_nonempty.mp hQn, fun he => hQT (by rw [he]), rfl⟩,
      Finset.map_insert _ _ _⟩

private theorem scaleThreeShellMarker_hasCoordinates {β : Type*} [DecidableEq β]
    {T : Finset β} {j : β} (hT : T.card = 3) (hj : j ∉ T) :
    ∃ (e : Fin 4 ↪ β) (i : Fin 4), e i = j ∧ (Finset.univ : Finset (Fin 4)).map e = insert j T ∧
      (scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase i) i).image
        (coordinateFourCubeVertex ∅ e) = scaleThreeShellMarker T j := by
  let B := insert j T
  have hB : B.card = 4 := by rw [Finset.card_insert_of_notMem hj, hT]
  let e := (B.equivFinOfCardEq hB).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have he : (Finset.univ : Finset (Fin 4)).map e = B := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact ((B.equivFinOfCardEq hB).symm i).prop
    · intro hx
      exact Finset.mem_map.mpr ⟨B.equivFinOfCardEq hB ⟨x, hx⟩, Finset.mem_univ _,
        congrArg Subtype.val ((B.equivFinOfCardEq hB).symm_apply_apply ⟨x, hx⟩)⟩
  have hjB : j ∈ (Finset.univ : Finset (Fin 4)).map e := by
    rw [he]
    exact Finset.mem_insert_self _ _
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hjB
  refine ⟨e, i, hi, he, ?_⟩
  have hv : coordinateFourCubeVertex ∅ e = fun F => F.map e := by
    funext F
    exact Finset.empty_union _
  have hErase : B.erase j = T := Finset.erase_insert hj
  rw [hv, scaleThreeShellMarker_image, Finset.map_erase, he, hi, hErase]


private theorem scaleThreeShellMarker_diameter {β : Type*} [DecidableEq β] {T X Y : Finset β} {j : β}
    (hT : T.card = 3) (hj : j ∉ T)
    (hX : X ∈ scaleThreeShellMarker T j) (hY : Y ∈ scaleThreeShellMarker T j) :
    (X ∆ Y).card ≤ 3 := by
  obtain ⟨e, i, _, _, hEq⟩ := scaleThreeShellMarker_hasCoordinates hT hj
  rw [← hEq] at hX hY
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
  rw [coordinateFourCubeVertex_symmDiff_card (Finset.disjoint_empty_left _)]
  exact scaleThreeShellMarker_template_diameter i p hp q hq

private theorem scaleThreeShellMarker_maximal {β : Type*} [DecidableEq β] {T X : Finset β} {j : β}
    (hT : T.card = 3) (hj : j ∉ T) (hX : X ∉ scaleThreeShellMarker T j) :
    ∃ Y ∈ scaleThreeShellMarker T j, 3 < (X ∆ Y).card := by
  obtain ⟨e, i, _, _, hEq⟩ := scaleThreeShellMarker_hasCoordinates hT hj
  rw [← hEq] at hX ⊢
  exact coordinateFourCube_template_far (Finset.disjoint_empty_left _) _
    (scaleThreeShellMarker_template_far i) hX

omit [Fintype α] in
private theorem scaleThreeShellSixFacet_maximal {T : Finset α} (hT : T.card = 3)
    {i : α} (hi : i ∉ T) {D : Set (Finset α)} (hD : D ⊆ scaleThreeShellTripleLink A T)
    {F : Finset D} (hF : F ∈ scaleThreeRipsComplex D)
    (hsub : scaleThreeShellSixFacet T i ⊆ F.image Subtype.val) :
    F.image Subtype.val = scaleThreeShellSixFacet T i := by
  apply Finset.Subset.antisymm _ hsub
  intro X hx
  obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hx
  have hxD := hD x.prop
  by_contra hxSix
  have hx0 : x.val ≠ ∅ := by
    rcases tripleLink_shape hT hxD with h | ⟨k, _, _, P, _, hEq⟩
    · exact (Finset.card_pos.mp h.2.1).ne_empty
    · rw [hEq]
      exact (Finset.insert_nonempty _ _).ne_empty
  obtain ⟨Y, hY, hd⟩ := scaleThreeShellMarker_maximal hT hi (X := x.val)
    (by simpa only [scaleThreeShellMarker, Finset.mem_insert, hx0, hxD.2.2, false_or] using hxSix)
  have he : (x.val ∆ T) ∆ T ∈ scaleThreeTranslatedLink T := by simpa using hxD.1
  obtain ⟨hxEarlier, hxsmall⟩ := mem_scaleThreeTranslatedLink_iff.mp he
  rw [symmDiff_symmDiff_cancel_right] at hxsmall
  simp only [scaleThreeShellMarker, Finset.mem_insert] at hY
  rcases hY with hY | hY | hY
  · rw [hY, show (∅ : Finset α) = ⊥ from rfl, symmDiff_bot] at hd
    exact (not_lt_of_ge hxsmall) hd
  · rw [hY] at hd
    have hxkey : scaleThreeFiltrationKey (x.val ∆ T) < scaleThreeFiltrationKey T := hxEarlier
    exact (not_lt_of_ge ((scaleThreeFiltrationKey_card_le hxkey.le).trans hT.le)) hd
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hsub hY)
    have hne : x ≠ y := by
      intro h
      subst y
      simp at hd
    exact (not_lt_of_ge (hF.2 hxf hy hne).2) hd

private def scaleThreeShellTripleTrim (A T : Finset α) {D : Set (Finset α)} (F : Finset D) : Prop :=
  ∀ i ∈ A, (∀ t ∈ T, i < t) → ¬ scaleThreeShellSixFacet T i ⊆ F.image Subtype.val

omit [Fintype α] in
private theorem scaleThreeShellTripleTrim_mono {T : Finset α} {D : Set (Finset α)} {F S : Finset D}
    (h : scaleThreeShellTripleTrim A T F) (hs : S ⊆ F) : scaleThreeShellTripleTrim A T S :=
  fun i hi hiT hsub => h i hi hiT (hsub.trans (Finset.image_subset_image hs))

private theorem scaleThreeShellTripleTrim_isStar {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3)
    (hj : j ∉ T) {F : Finset (TripleLayerVertices A T j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j))
    (htrim : scaleThreeShellTripleTrim A T F) : scaleThreeShellTripleLinkLayerStar A T j F := by
  by_contra hn
  obtain ⟨hjA, hjT⟩ := (scaleThreeShellTripleLinkLayer_hasNonstar_iff hTA hT hj).mp ⟨F, hF, hn⟩
  apply htrim j hjA hjT
  obtain ⟨hNew, hAll⟩ := tripleLayerLabels_eq_core_of_nonstar hTA hT hj hF hn
  intro V hV
  obtain ⟨P, hPsub, hPn, hPT, rfl⟩ := mem_scaleThreeShellSixFacet.mp hV
  have hP : P ∈ tripleLinkCore T :=
    ⟨hPsub, Finset.card_pos.mpr hPn, Finset.card_lt_card (hPsub.ssubset_of_ne hPT)⟩
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hAll.symm ▸ Set.mem_toFinset.mpr hP)
  refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
  change v.val.erase j = P at he
  exact (tripleLinkThrough_new_shape hT hj v.prop (hNew v hv)).2.trans (congrArg (insert j) he)

/-- Removing the six-vertex facets in a shell three-set link layer leaves
a space homotopy equivalent to the similarly trimmed preceding layer. -/
private theorem scaleThreeShellTripleTrim_layerEquiv {T : Finset α} (hTA : T ⊆ A)
    (hT : T.card = 3) (hj : j ∉ T) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeShellTripleLinkThrough A T j))
        (scaleThreeShellTripleTrim A T) ≃ₕ
      realizationOnFaces (scaleThreeRipsComplex (scaleThreeShellTripleLinkBefore A T j))
        (scaleThreeShellTripleTrim A T)) := by
  let D := scaleThreeShellTripleLinkThrough A T j
  let E := scaleThreeShellTripleLinkBefore A T j
  let O : Set D := {v | v.val ∈ E}
  let G := scaleThreeRipsGraph D
  let P (F : Finset D) := scaleThreeShellTripleTrim A T F
  have hh {F : Finset D} {c : D} (hc : c ∈ O) (_ : P F)
      (hnew : ∃ v ∈ F, v ∉ O) (hface : insert c F ∈ cliqueComplex G) : P (insert c F) := by
    intro i _ hi hsub
    have hiT : i ∉ T := fun h => (lt_irrefl _) (hi i h)
    have he := scaleThreeShellSixFacet_maximal hT hiT (fun (x : Finset α) (hx : x ∈ D) => hx.1) hface hsub
    obtain ⟨v, hv, hvO⟩ := hnew
    have hcSix : c.val ∈ scaleThreeShellSixFacet T i :=
      he ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    obtain ⟨Q, _, _, _, hcQ⟩ := mem_scaleThreeShellSixFacet.mp hcSix
    have hij := hc.2 i (hcQ.symm ▸ Finset.mem_insert_self _ _) hiT
    have hvSix : v.val ∈ scaleThreeShellSixFacet T i :=
      he ▸ Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hv)
    obtain ⟨R, hRT, _, _, hvR⟩ := mem_scaleThreeShellSixFacet.mp hvSix
    refine hvO ⟨v.prop.1, fun k hk hkT => ?_⟩
    rcases Finset.mem_insert.mp (hvR ▸ hk) with rfl | hkR
    · exact hij
    · exact (hkT (hRT hkR)).elim
  obtain ⟨e⟩ := starClusterRealizationEquiv_onFaces (G := G) (O := O) P
    (fun {_ _} _ hp ht _ => scaleThreeShellTripleTrim_mono hp ht) (fun {_ _} => hh)
    (scaleThreeShellTripleLinkLayer_centers hTA hT hj)
  let c := cliqueComplexIsoOfGraphIso (scaleThreeShellTripleLinkLayer_graphIso A T j)
  let eOld := realizationOnFacesHomeomorphOfIso c (fun S : Finset O => P (S.image Subtype.val))
    (scaleThreeShellTripleTrim A T) (fun F => by
      change scaleThreeShellTripleTrim A T (F.image (Subtype.val : O → D)) ↔
        scaleThreeShellTripleTrim A T (F.image c.toEquiv)
      unfold scaleThreeShellTripleTrim
      rw [Finset.image_image, Finset.image_image]
      rfl)
  let X := realizationOnFaces (scaleThreeRipsComplex D) P
  let Y := realizationOnFaces (scaleThreeRipsComplex D) (fun F => starClusterFace G O F ∧ P F)
  let f : X ≃ₜ Y :=
    ⟨⟨fun x => ⟨x.val, scaleThreeShellTripleTrim_isStar hTA hT hj x.val.prop x.prop, x.prop⟩,
      fun x => ⟨x.val, x.prop.2⟩, fun _ => rfl, fun _ => rfl⟩,
      continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  exact ⟨f.toHomotopyEquiv.trans (e.trans eOld.toHomotopyEquiv)⟩

/-- The number of ways to insert a coordinate below every member of a shell
three-set, within the given shell ground set. -/
def scaleThreeShellTripleSphereCount (A T : Finset α) : ℕ :=
  (A.filter fun j => ∀ t ∈ T, j < t).card

private def scaleThreeShellTripleLinkCutoff {n : ℕ} (A T : Finset (Fin n)) (k : ℕ) :
    Set (Finset (Fin n)) :=
  {F | F ∈ scaleThreeShellTripleLink A T ∧ ∀ j ∈ F, j ∉ T → j.val < k}

private theorem scaleThreeShellTripleLinkCutoff_zero {n : ℕ} {A T : Finset (Fin n)}
    (hTA : T ⊆ A) (hT : T.card = 3) : scaleThreeShellTripleLinkCutoff A T 0 = tripleLinkCore T := by
  ext F
  constructor
  · intro h
    rcases tripleLink_shape hT h.1 with h' | ⟨j, _, hj, P, _, rfl⟩
    · exact h'
    · exact (Nat.not_lt_zero _ (h.2 j (Finset.mem_insert_self _ _) hj)).elim
  · intro h
    have hB := tripleLinkCore_mem_before (j := T.min' (Finset.card_pos.mp (by omega))) hTA hT h
    exact ⟨hB.1, fun j hj hn => (hn (h.1 hj)).elim⟩

private theorem scaleThreeShellTripleLinkCutoff_succ {n : ℕ} (A T : Finset (Fin n))
    (j : Fin n) : scaleThreeShellTripleLinkCutoff A T (j.val + 1) = scaleThreeShellTripleLinkThrough A T j := by
  ext F
  change (F ∈ scaleThreeShellTripleLink A T ∧ ∀ i ∈ F, i ∉ T → i.val < j.val + 1) ↔
    (F ∈ scaleThreeShellTripleLink A T ∧ ∀ i ∈ F, i ∉ T → i.val ≤ j.val)
  simp

private theorem scaleThreeShellTripleLinkCutoff_all {n : ℕ} (A T : Finset (Fin n)) :
    scaleThreeShellTripleLinkCutoff A T n = scaleThreeShellTripleLink A T := by
  ext F
  exact ⟨And.left, fun h => ⟨h, fun j _ _ => j.isLt⟩⟩

private theorem scaleThreeShellSixFacet_nonempty {β : Type*} [DecidableEq β] {T : Finset β} (j : β)
    (hT : T.card = 3) : (scaleThreeShellSixFacet T j).Nonempty := by
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  refine ⟨insert j {t}, mem_scaleThreeShellSixFacet.mpr
    ⟨{t}, Finset.singleton_subset_iff.mpr ht, Finset.singleton_nonempty _, ?_, rfl⟩⟩
  intro he
  rw [← he, Finset.card_singleton] at hT
  omega

private theorem scaleThreeShellTripleTrim_base {n : ℕ} {A T : Finset (Fin n)} (hT : T.card = 3) :
    ContractibleSpace (realizationOnFaces (scaleThreeRipsComplex (tripleLinkCore T))
      (scaleThreeShellTripleTrim A T)) := by
  have hNonempty : (tripleLinkCore T).toFinset.Nonempty := by
    rw [← Finset.card_pos, tripleLinkCore_toFinset_card hT]
    decide
  obtain ⟨r, hr⟩ := hNonempty
  let v : tripleLinkCore T := ⟨r, Set.mem_toFinset.mp hr⟩
  let X := geometricRealization (scaleThreeRipsComplex (tripleLinkCore T))
  let : ContractibleSpace X :=
    scaleThreeRips_contractible_of_center v (fun x => tripleLinkCore_pair_distance hT v.prop x.prop)
  have hall (x : X) : scaleThreeShellTripleTrim A T x.val.weights.support := by
    intro i _ hi hsub
    obtain ⟨V, hV⟩ := scaleThreeShellSixFacet_nonempty i hT
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (hsub hV)
    obtain ⟨P, _, _, _, hEq⟩ := mem_scaleThreeShellSixFacet.mp hV
    exact (lt_irrefl _) (hi i (w.prop.1 (hEq.symm ▸ Finset.mem_insert_self _ _)))
  let e : realizationOnFaces (scaleThreeRipsComplex (tripleLinkCore T)) (scaleThreeShellTripleTrim A T) ≃ₜ X :=
    ⟨⟨Subtype.val, fun x => ⟨x, hall x⟩, fun _ => rfl, fun _ => rfl⟩,
      continuous_subtype_val, continuous_id.subtype_mk _⟩
  exact e.contractibleSpace

private theorem scaleThreeShellTripleTrim_contractible {n : ℕ} {A T : Finset (Fin n)}
    (hTA : T ⊆ A) (hT : T.card = 3) :
    ContractibleSpace (realizationOnFaces (scaleThreeRipsComplex (scaleThreeShellTripleLink A T))
      (scaleThreeShellTripleTrim A T)) := by
  have hCut (k : ℕ) (hk : k ≤ n) : ContractibleSpace
      (realizationOnFaces (scaleThreeRipsComplex (scaleThreeShellTripleLinkCutoff A T k))
        (scaleThreeShellTripleTrim A T)) := by
    induction k with
    | zero =>
      rw [scaleThreeShellTripleLinkCutoff_zero hTA hT]
      exact scaleThreeShellTripleTrim_base hT
    | succ k ih =>
      let j : Fin n := ⟨k, by omega⟩
      have hb : scaleThreeShellTripleLinkBefore A T j = scaleThreeShellTripleLinkCutoff A T k := rfl
      have ht : scaleThreeShellTripleLinkCutoff A T (k + 1) = scaleThreeShellTripleLinkThrough A T j :=
        scaleThreeShellTripleLinkCutoff_succ A T j
      rw [ht]
      have hOld := ih (by omega)
      rw [← hb] at hOld
      by_cases hj : j ∈ T
      · have he : scaleThreeShellTripleLinkThrough A T j = scaleThreeShellTripleLinkBefore A T j := by
          ext F
          refine ⟨fun h => ⟨h.1, fun i hi hiT => ?_⟩, fun h => tripleLinkBefore_subset_through A T j h⟩
          exact (h.2 i hi hiT).lt_of_ne (fun he => hiT (he.symm ▸ hj))
        rwa [he]
      · obtain ⟨e⟩ := scaleThreeShellTripleTrim_layerEquiv hTA hT hj
        exact e.contractibleSpace
  rw [← scaleThreeShellTripleLinkCutoff_all A T]
  exact hCut _ le_rfl

/-- The full translated link of a three-set in the deletion shell has one
five-sphere for every allowed coordinate below the three-set. -/
theorem scaleThreeShellTripleLink_bouquet {n : ℕ} {A T : Finset (Fin n)}
    (hTA : T ⊆ A) (hT : T.card = 3) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeShellTripleLink A T)) ≃ₕ
      SphereBouquet 5 (scaleThreeShellTripleSphereCount A T)) := by
  let count (k : ℕ) := (A.filter fun j => j.val < k ∧ ∀ t ∈ T, j < t).card
  have hCut (k : ℕ) (hk : k ≤ n) : Nonempty
      (geometricRealization (scaleThreeRipsComplex (scaleThreeShellTripleLinkCutoff A T k)) ≃ₕ
        SphereBouquet 5 (count k)) := by
    induction k with
    | zero =>
      have he := scaleThreeShellTripleLinkCutoff_zero hTA hT
      have hzero : count 0 = 0 := by simp [count]
      rw [he, hzero]
      have hNonempty : (tripleLinkCore T).toFinset.Nonempty := by
        rw [← Finset.card_pos, tripleLinkCore_toFinset_card hT]
        decide
      obtain ⟨r, hr⟩ := hNonempty
      let v : tripleLinkCore T := ⟨r, Set.mem_toFinset.mp hr⟩
      let : ContractibleSpace (geometricRealization (scaleThreeRipsComplex (tripleLinkCore T))) :=
        scaleThreeRips_contractible_of_center v (fun x => tripleLinkCore_pair_distance hT v.prop x.prop)
      exact ContractibleSpace.hequiv_unit _
    | succ k ih =>
      let j : Fin n := ⟨k, by omega⟩
      have hb : scaleThreeShellTripleLinkBefore A T j = scaleThreeShellTripleLinkCutoff A T k := rfl
      have ht : scaleThreeShellTripleLinkThrough A T j = scaleThreeShellTripleLinkCutoff A T (k + 1) :=
        (scaleThreeShellTripleLinkCutoff_succ A T j).symm
      obtain ⟨e⟩ := ih (by omega)
      rw [← hb] at e
      rw [← ht]
      have hc : count (k + 1) = count k + if j ∈ A ∧ (∀ t ∈ T, j < t) then 1 else 0 := by
        by_cases he : j ∈ A ∧ (∀ t ∈ T, j < t)
        · rw [ite_eq_left he]
          have hun : A.filter (fun i => i.val < k + 1 ∧ ∀ t ∈ T, i < t) =
              insert j (A.filter fun i => i.val < k ∧ ∀ t ∈ T, i < t) := by
            ext i
            by_cases hi : i = j
            · subst i
              simp [j, he.1]
              exact he.2
            · have hv : i.val ≠ k := fun he => hi (Fin.ext he)
              have hh : i.val < k + 1 ↔ i.val < k := by omega
              simp only [Finset.mem_filter, Finset.mem_insert, hi, false_or, hh]
          unfold count
          rw [hun, Finset.card_insert_of_notMem]
          simp [j]
        · rw [ite_eq_right he, Nat.add_zero]
          unfold count
          congr 1
          ext i
          simp only [Finset.mem_filter]
          by_cases hi : i = j
          · subst i
            simp [j, he]
          · have hv : i.val ≠ k := fun he => hi (Fin.ext he)
            have hh : i.val < k + 1 ↔ i.val < k := by omega
            rw [hh]
      rw [hc]
      by_cases hj : j ∈ T
      · have he : scaleThreeShellTripleLinkThrough A T j = scaleThreeShellTripleLinkBefore A T j := by
          ext F
          constructor
          · intro h
            exact ⟨h.1, fun i hi hiT => (h.2 i hi hiT).lt_of_ne (fun he => hiT (he.symm ▸ hj))⟩
          · exact fun h => tripleLinkBefore_subset_through A T j h
        rw [he, ite_eq_right (fun h => (lt_irrefl _) (h.2 j hj)), Nat.add_zero]
        exact ⟨e⟩
      · have he := scaleThreeShellTripleLinkLayer_bouquet hTA hT hj (count k) e
        dsimp only at he
        have hIff := scaleThreeShellTripleLinkLayer_hasNonstar_iff hTA hT hj
        by_cases h : j ∈ A ∧ ∀ t ∈ T, j < t
        · rw [ite_eq_left (hIff.mpr h)] at he
          rw [ite_eq_left h]
          exact he
        · rw [ite_eq_right (h ∘ hIff.mp)] at he
          rw [ite_eq_right h]
          exact he
  have ht := scaleThreeShellTripleLinkCutoff_all A T
  have hc : count n = scaleThreeShellTripleSphereCount A T := by
    unfold count scaleThreeShellTripleSphereCount
    congr 1
    ext j
    simp
  rw [← ht, ← hc]
  exact hCut n le_rfl

private def scaleThreeShellPrefix (A T : Finset α) : Set (Finset α) :=
  scaleThreeLinkDeletionShell A ∩ scaleThreePrefix T

private def scaleThreeShellEarlier (A T : Finset α) : Set (Finset α) :=
  scaleThreeLinkDeletionShell A ∩ scaleThreeEarlierFamily T

private def scaleThreeShellApex {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3) : scaleThreeShellPrefix A T :=
  ⟨T, ⟨hTA, Finset.card_pos.mp (by omega), hT.le⟩, le_rfl (a := scaleThreeFiltrationKey T)⟩

omit [Fintype α] in
private theorem shell_sdiff_subset {S T A : Finset α} (hS : S ⊆ A) (hT : T ⊆ A) : S ∆ T ⊆ A :=
  Finset.symmDiff_subset_union.trans (Finset.union_subset hS hT)

private def scaleThreeShellPrefixLinkIso {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3) :
    AbstractComplexIso (vertexLink (scaleThreeRipsComplex (scaleThreeShellPrefix A T))
      (scaleThreeShellApex hTA hT)) (scaleThreeRipsComplex (scaleThreeShellTripleLink A T)) := by
  let G := scaleThreeRipsGraph (scaleThreeShellPrefix A T)
  let a := scaleThreeShellApex hTA hT
  let e : LinkVertex (cliqueComplex G) a ≃ scaleThreeShellTripleLink A T :=
    { toFun := fun v => by
        have hv := (mem_cliqueLinkVertex_iff_adj G a v.val).mp v.prop
        have hle : scaleThreeFiltrationKey v.val.val ≤ scaleThreeFiltrationKey T := v.val.prop.2
        have hne : v.val.val ≠ T := fun h => v.prop.1 (Subtype.ext h)
        have hlt : scaleThreeFiltrationKey v.val.val < scaleThreeFiltrationKey T :=
          lt_of_le_of_ne hle fun h => hne (scaleThreeFiltrationKey_injective h)
        refine ⟨v.val.val ∆ T, mem_scaleThreeTranslatedLink_iff.mpr ⟨hlt, ?_⟩,
          shell_sdiff_subset v.val.prop.1.1 hTA, ?_⟩
        · exact symmDiff_comm T v.val.val ▸ hv.2
        · intro he
          have h := congrArg (· ∆ T) he
          rw [symmDiff_symmDiff_cancel_right, symmDiff_self] at h
          exact v.val.prop.1.2.1.ne_empty h
      invFun := fun F => by
        have hF : (F.val ∆ T) ∆ T ∈ scaleThreeTranslatedLink T := by simpa using F.prop.1
        obtain ⟨hlt, hd⟩ := mem_scaleThreeTranslatedLink_iff.mp hF
        have hkey : scaleThreeFiltrationKey (F.val ∆ T) < scaleThreeFiltrationKey T := hlt
        have hn : (F.val ∆ T).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun h => F.prop.2.2 (Finset.symmDiff_eq_empty.mp h)
        let v : scaleThreeShellPrefix A T := ⟨F.val ∆ T,
          ⟨shell_sdiff_subset F.prop.2.1 hTA, hn, (scaleThreeFiltrationKey_card_le hkey.le).trans hT.le⟩,
          hkey.le⟩
        refine ⟨v, (mem_cliqueLinkVertex_iff_adj G a v).mpr ⟨?_, ?_⟩⟩
        · intro h
          have he : T = F.val ∆ T := congrArg Subtype.val h
          rw [← he] at hkey
          exact (lt_irrefl _) hkey
        · exact symmDiff_comm (F.val ∆ T) T ▸ hd
      left_inv := fun v => Subtype.ext (Subtype.ext (symmDiff_symmDiff_cancel_right T v.val.val))
      right_inv := fun F => Subtype.ext (symmDiff_symmDiff_cancel_right T F.val) }
  let g : G.induce {v | v ≠ a ∧ insert a ({v} : Finset (scaleThreeShellPrefix A T)) ∈ cliqueComplex G} ≃g
      scaleThreeRipsGraph (scaleThreeShellTripleLink A T) := by
    refine ⟨e, ?_⟩
    intro x y
    change (e x ≠ e y ∧ ((x.val.val ∆ T) ∆ (y.val.val ∆ T)).card ≤ 3) ↔
      (x.val ≠ y.val ∧ (x.val.val ∆ y.val.val).card ≤ 3)
    rw [symmDiff_toggle_pair]
    exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))
  refine ⟨e, fun S => ?_⟩
  exact ((cliqueComplexIsoOfGraphIso g).map_face_iff S).trans
    (Iff.of_eq (congrArg (fun L : AbstractSimplicialComplex (LinkVertex (cliqueComplex G) a) => S ∈ L)
      (vertexLink_cliqueComplex_eq G a).symm))

private def scaleThreeShellPrefixDeletionIso {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3) :
    AbstractComplexIso (vertexDeletion (scaleThreeRipsComplex (scaleThreeShellPrefix A T))
      (scaleThreeShellApex hTA hT)) (scaleThreeRipsComplex (scaleThreeShellEarlier A T)) := by
  let a := scaleThreeShellApex hTA hT
  let e : {v : scaleThreeShellPrefix A T // v ≠ a} ≃ scaleThreeShellEarlier A T :=
    { toFun := fun v => ⟨v.val.val, v.val.prop.1,
        lt_of_le_of_ne v.val.prop.2 (fun he => v.prop (Subtype.ext (scaleThreeFiltrationKey_injective he)))⟩
      invFun := fun v => by
        have hv : scaleThreeFiltrationKey v.val < scaleThreeFiltrationKey T := v.prop.2
        refine ⟨⟨v.val, v.prop.1, hv.le⟩, ?_⟩
        intro he
        have he' : v.val = T := congrArg Subtype.val he
        rw [he'] at hv
        exact (lt_irrefl _) hv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let G := scaleThreeRipsGraph (scaleThreeShellPrefix A T)
  have he : vertexDeletion (cliqueComplex G) a = cliqueComplex (G.induce {v | v ≠ a}) := by
    ext S
    change S.image Subtype.val ∈ cliqueComplex G ↔ S ∈ cliqueComplex (G.induce {v | v ≠ a})
    simp [mem_cliqueComplex_iff, Finset.coe_image, isClique_induce_iff]
  let g : G.induce {v | v ≠ a} ≃g scaleThreeRipsGraph (scaleThreeShellEarlier A T) := by
    refine ⟨e, ?_⟩
    intro x y
    change e x ≠ e y ∧ (x.val.val ∆ y.val.val).card ≤ 3 ↔
      x.val ≠ y.val ∧ (x.val.val ∆ y.val.val).card ≤ 3
    exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))
  refine ⟨e, fun S => ?_⟩
  exact ((cliqueComplexIsoOfGraphIso g).map_face_iff S).trans
    (Iff.of_eq (congrArg (fun L : AbstractSimplicialComplex {v : scaleThreeShellPrefix A T // v ≠ a} =>
      S ∈ L) he.symm))

private theorem scaleThreeDeletionShell_stage {n : ℕ} {A T : Finset (Fin n)} (hTA : T ⊆ A)
    (hT : T.card = 3) (b : ℕ)
    (eOld : geometricRealization (scaleThreeRipsComplex (scaleThreeShellEarlier A T)) ≃ₕ SphereBouquet 6 b) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeShellPrefix A T)) ≃ₕ
      SphereBouquet 6 (b + scaleThreeShellTripleSphereCount A T)) := by
  let K := scaleThreeRipsComplex (scaleThreeShellPrefix A T)
  let v := scaleThreeShellApex hTA hT
  obtain ⟨eL⟩ := scaleThreeShellTripleLink_bouquet hTA hT
  let eX := (realizationHomotopyEquivOfIso (scaleThreeShellPrefixDeletionIso hTA hT)).trans eOld
  let eLink := (realizationHomotopyEquivOfIso (scaleThreeShellPrefixLinkIso hTA hT)).trans eL
  let f := vertexLinkInclusion K v
  have hf : f.Nullhomotopic := by
    apply nullhomotopic_of_models eLink eX _ f
    intro g
    obtain ⟨H⟩ := sphereBouquet_source_fixedNullhomotopy (g (sphereBouquetBasepoint 5 _))
      (fun f => sphereBouquet_target_fixedNullhomotopy_at 6 (sphere_fixedNullhomotopy_of_lt (by decide)) b
        f (g (sphereBouquetBasepoint 5 _))) _ g rfl
    exact H.toNullhomotopic
  let eCone := mappingConeSphereBouquetModelEquiv f 5 b (scaleThreeShellTripleSphereCount A T) eX eLink hf
  exact ⟨(deletionLinkMappingConeHomeomorph K v).symm.toHomotopyEquiv.trans eCone⟩

private def scaleThreeShellSevenFacet {β : Type*} [DecidableEq β] (T : Finset β) (j : β) :
    Finset (Finset β) :=
  insert T (scaleThreeShellSixFacet T j)

omit [Fintype α] in
private theorem scaleThreeShellSixFacet_before {T F : Finset α} (hT : T.card = 3)
    (hj : ∀ t ∈ T, j < t) (hF : F ∈ scaleThreeShellSixFacet T j) :
    F ∈ scaleThreeEarlierFamily T := by
  obtain ⟨P, hPT, _, hPne, rfl⟩ := mem_scaleThreeShellSixFacet.mp hF
  have hjT : j ∉ T := fun h => (lt_irrefl _) (hj _ h)
  have hc : P.card < 3 := hT ▸ Finset.card_lt_card (hPT.ssubset_of_ne hPne)
  rw [scaleThreeEarlierFamily, Set.mem_ofPred_eq]
  have hcard : (insert j P).card = P.card + 1 := Finset.card_insert_of_notMem (fun h => hjT (hPT h))
  by_cases h2 : P.card = 2
  · have hdiff : (T \ P).card = 1 := by rw [Finset.card_sdiff_of_subset hPT, hT, h2]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiff
    have hiT : i ∈ T := Finset.sdiff_subset (hi.symm ▸ Finset.mem_singleton_self i)
    have hTo : T \ insert j P = {i} := by
      rw [← hi]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun he => hjT (he ▸ h.1), h.2⟩⟩
    have hFrom : insert j P \ T = {j} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun hx => h.2 (hPT hx)), fun h => ⟨Or.inl h, h ▸ hjT⟩⟩
    exact (scaleThree_swap_lt_iff hTo hFrom (by omega)).mpr (hj _ hiT)
  · exact scaleThreeFiltrationKey_lt_of_card_lt (by omega)

omit [Fintype α] in
private theorem scaleThreeShellSevenFacet_max_key {T F : Finset α} (hT : T.card = 3)
    (hj : ∀ t ∈ T, j < t) (hF : F ∈ scaleThreeShellSevenFacet T j) :
    scaleThreeFiltrationKey F ≤ scaleThreeFiltrationKey T := by
  rcases Finset.mem_insert.mp hF with rfl | h
  · exact le_rfl
  · exact (show scaleThreeFiltrationKey F < scaleThreeFiltrationKey T from
      scaleThreeShellSixFacet_before hT hj h).le

private theorem scaleThreeShellSixFacet_toggle {β : Type*} [DecidableEq β] {T F : Finset β} {j : β}
    (hj : j ∉ T) : F ∆ T ∈ scaleThreeShellSixFacet T j ↔ F ∈ scaleThreeShellSixFacet T j := by
  have step (X : Finset β) (h : X ∈ scaleThreeShellSixFacet T j) :
      X ∆ T ∈ scaleThreeShellSixFacet T j := by
    obtain ⟨P, hPT, hPn, hPne, rfl⟩ := mem_scaleThreeShellSixFacet.mp h
    refine mem_scaleThreeShellSixFacet.mpr ⟨T \ P, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · exact Finset.nonempty_iff_ne_empty.mpr fun he =>
        hPne (Finset.Subset.antisymm hPT (Finset.sdiff_eq_empty_iff_subset.mp he))
    · intro he
      obtain ⟨p, hp⟩ := hPn
      exact (Finset.mem_sdiff.mp (he.symm ▸ hPT hp)).2 hp
    · ext t
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_sdiff]
      have h₁ : t ∈ P → t ∈ T := fun h => hPT h
      have h₂ : t = j → t ∉ T := fun he => he ▸ hj
      tauto
  exact ⟨fun h => by simpa only [symmDiff_symmDiff_cancel_right] using step _ h, step F⟩

private theorem scaleThreeShellSevenFacet_maximal {β : Type*} [DecidableEq β]
    {T : Finset β} (hT : T.card = 3) {j : β} (hj : j ∉ T)
    {D : Set (Finset β)} (hD : ∀ X ∈ D, X.Nonempty ∧ X.card ≤ 3) {F : Finset D}
    (hF : F ∈ scaleThreeRipsComplex D) (hsub : scaleThreeShellSevenFacet T j ⊆ F.image Subtype.val) :
    F.image Subtype.val = scaleThreeShellSevenFacet T j := by
  apply Finset.Subset.antisymm _ hsub
  intro X hx
  obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hx
  by_contra hn
  have hxD := hD x.val x.prop
  obtain ⟨Y, hY, hd⟩ := scaleThreeShellMarker_maximal hT hj (X := x.val)
    (by simpa only [scaleThreeShellMarker, scaleThreeShellSevenFacet, Finset.mem_insert,
      hxD.1.ne_empty, false_or] using hn)
  have hY' : Y = ∅ ∨ Y ∈ scaleThreeShellSevenFacet T j := Finset.mem_insert.mp hY
  rcases hY' with rfl | hY'
  · rw [show (∅ : Finset β) = ⊥ from rfl, symmDiff_bot] at hd
    exact (not_lt_of_ge hxD.2) hd
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hsub hY')
    have hne : x ≠ y := by
      intro h
      subst y
      simp at hd
    exact (not_lt_of_ge (hF.2 hxf hy hne).2) hd

private def scaleThreeShellAvoids (A : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ T ∈ A.powersetCard 3, ∀ j ∈ A, (∀ t ∈ T, j < t) → ¬ scaleThreeShellSevenFacet T j ⊆ F

private def scaleThreeShellTrim (A : Finset α) {D : Set (Finset α)} (F : Finset D) : Prop :=
  scaleThreeShellAvoids A (F.image Subtype.val)

omit [Fintype α] in
private theorem scaleThreeShellTrim_mono {D : Set (Finset α)} {F S : Finset D}
    (h : scaleThreeShellTrim A F) (hs : S ⊆ F) : scaleThreeShellTrim A S :=
  fun T hT j hj hjT hsub => h T hT j hj hjT (hsub.trans (Finset.image_subset_image hs))

private theorem scaleThreeShellSixFacet_card {T : Finset α} (hT : T.card = 3) (hj : j ∉ T) :
    (scaleThreeShellSixFacet T j).card = 6 := by
  have he : (tripleLinkCore T).toFinset = (T.powerset.erase ∅).erase T := by
    ext Q
    simp only [Set.mem_toFinset, Finset.mem_erase, Finset.mem_powerset]
    change Q ⊆ T ∧ 0 < Q.card ∧ Q.card < T.card ↔ Q ≠ T ∧ Q ≠ ∅ ∧ Q ⊆ T
    exact ⟨fun h => ⟨fun he => (lt_irrefl _) (he ▸ h.2.2), (Finset.card_pos.mp h.2.1).ne_empty, h.1⟩,
      fun h => ⟨h.2.2, Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h.2.1),
        Finset.card_lt_card (h.2.2.ssubset_of_ne h.1)⟩⟩
  rw [scaleThreeShellSixFacet, ← he, Finset.card_image_of_injOn, tripleLinkCore_toFinset_card hT]
  intro P hP Q hQ he
  have hP' : P ⊆ T := (Set.mem_toFinset.mp hP).1
  have hQ' : Q ⊆ T := (Set.mem_toFinset.mp hQ).1
  have he' := congrArg (fun S : Finset α => S.erase j) he
  rwa [Finset.erase_insert (fun h => hj (hP' h)), Finset.erase_insert (fun h => hj (hQ' h))] at he'

private theorem scaleThreeShellSevenFacet_card {T : Finset α} (hT : T.card = 3) (hj : j ∉ T) :
    (scaleThreeShellSevenFacet T j).card = 7 := by
  have hn : T ∉ scaleThreeShellSixFacet T j := by
    intro h
    obtain ⟨P, _, _, _, he⟩ := mem_scaleThreeShellSixFacet.mp h
    exact hj (he.symm ▸ Finset.mem_insert_self _ _)
  rw [scaleThreeShellSevenFacet, Finset.card_insert_of_notMem hn, scaleThreeShellSixFacet_card hT hj]

private theorem scaleThreeShellTrim_small {D : Set (Finset α)} {F : Finset D}
    (hF : F.card < 7) : scaleThreeShellTrim A F := by
  intro T hT j _ hj hsub
  have hc := Finset.card_le_card hsub
  rw [scaleThreeShellSevenFacet_card (Finset.mem_powersetCard.mp hT).2 (fun h => (lt_irrefl _) (hj _ h))] at hc
  exact (not_le_of_gt hF) (hc.trans Finset.card_image_le)

private def scaleThreeShellTrimComplex (A : Finset α) (D : Set (Finset α)) :
    AbstractSimplicialComplex D :=
  faceRestrictedComplex (scaleThreeRipsComplex D) (scaleThreeShellTrim A)
    (fun {_ _} _ hp ht _ => scaleThreeShellTrim_mono hp ht)
    (fun _ => scaleThreeShellTrim_small (by simp))

private def scaleThreeShellTripleTrimComplex (A T : Finset α) (hT : T.card = 3) (D : Set (Finset α)) :
    AbstractSimplicialComplex D :=
  faceRestrictedComplex (scaleThreeRipsComplex D) (scaleThreeShellTripleTrim A T)
    (fun {_ _} _ hp ht _ => scaleThreeShellTripleTrim_mono hp ht)
    (fun v i _ hi h => by
      have hc := Finset.card_le_card h
      rw [scaleThreeShellSixFacet_card hT (j := i) (fun hiT => (lt_irrefl _) (hi i hiT)),
        Finset.image_singleton, Finset.card_singleton] at hc
      omega)

omit [Fintype α] in
private theorem scaleThreeShellTrim_apex_iff {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3)
    {F : Finset (scaleThreeShellPrefix A T)}
    (hF : insert (scaleThreeShellApex hTA hT) F ∈ scaleThreeRipsComplex (scaleThreeShellPrefix A T)) :
    scaleThreeShellTrim A (insert (scaleThreeShellApex hTA hT) F) ↔
      ∀ j ∈ A, (∀ t ∈ T, j < t) →
        ¬ scaleThreeShellSixFacet T j ⊆ F.image (fun v => v.val ∆ T) := by
  let a := scaleThreeShellApex hTA hT
  constructor
  · intro h j hj hjT hsub
    apply h T (Finset.mem_powersetCard.mpr ⟨hTA, hT⟩) j hj hjT
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a F)
    · have hJ : j ∉ T := fun h => (lt_irrefl _) (hjT j h)
      have hh := hsub ((scaleThreeShellSixFacet_toggle hJ).mpr hW)
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hh
      have hvW : v.val = W := by
        simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ T) he
      exact Finset.mem_image.mpr ⟨v, Finset.mem_insert_of_mem hv, hvW⟩
  · intro h U hU j hj hjU hsub
    have hUcard := (Finset.mem_powersetCard.mp hU).2
    have hJ : j ∉ U := fun h => (lt_irrefl _) (hjU j h)
    have hEq := scaleThreeShellSevenFacet_maximal hUcard hJ
      (fun (v : Finset α) (hv : v ∈ scaleThreeShellPrefix A T) => ⟨hv.1.2.1, hv.1.2.2⟩) hF hsub
    have hInT : T ∈ scaleThreeShellSevenFacet U j :=
      hEq ▸ Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a F)
    have hTU := scaleThreeShellSevenFacet_max_key hUcard hjU hInT
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hsub (Finset.mem_insert_self U _))
    have hUT : scaleThreeFiltrationKey U ≤ scaleThreeFiltrationKey T := hu ▸ u.prop.2
    have hUTeq := scaleThreeFiltrationKey_injective (le_antisymm hUT hTU)
    rw [hUTeq] at hJ hjU hsub
    apply h j hj hjU
    intro W hW
    have hWt := (scaleThreeShellSixFacet_toggle hJ).mpr hW
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hsub (Finset.mem_insert_of_mem hWt))
    have hvF : v ∈ F := (Finset.mem_insert.mp hv).resolve_left (fun hvA => by
      have hvT : v.val = T := congrArg Subtype.val hvA
      have hvSix : v.val ∈ scaleThreeShellSixFacet T j := he.symm ▸ hWt
      have hTw : T ∈ scaleThreeShellSixFacet T j :=
        (Iff.of_eq (congrArg (fun X => X ∈ scaleThreeShellSixFacet T j) hvT)).mp hvSix
      obtain ⟨P, _, _, _, hEq⟩ := mem_scaleThreeShellSixFacet.mp hTw
      exact hJ (hEq.symm ▸ Finset.mem_insert_self _ _))
    exact Finset.mem_image.mpr ⟨v, hvF, he ▸ symmDiff_symmDiff_cancel_right T W⟩


private def scaleThreeShellTrimDeletionIso {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3) :
    AbstractComplexIso (vertexDeletion (scaleThreeShellTrimComplex A (scaleThreeShellPrefix A T))
      (scaleThreeShellApex hTA hT)) (scaleThreeShellTrimComplex A (scaleThreeShellEarlier A T)) := by
  let e := scaleThreeShellPrefixDeletionIso hTA hT
  refine ⟨e.toEquiv, fun F => ?_⟩
  change (_ ∈ scaleThreeRipsComplex _ ∧ scaleThreeShellTrim A (F.map e.toEquiv.toEmbedding)) ↔
    F.image Subtype.val ∈ scaleThreeRipsComplex (scaleThreeShellPrefix A T) ∧
      scaleThreeShellTrim A (F.image Subtype.val)
  refine and_congr (e.map_face_iff F) ?_
  unfold scaleThreeShellTrim
  rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
  rfl

private def scaleThreeShellTrimLinkIso {T : Finset α} (hTA : T ⊆ A) (hT : T.card = 3) :
    AbstractComplexIso (vertexLink (scaleThreeShellTrimComplex A (scaleThreeShellPrefix A T))
      (scaleThreeShellApex hTA hT)) (scaleThreeShellTripleTrimComplex A T hT (scaleThreeShellTripleLink A T)) := by
  let a := scaleThreeShellApex hTA hT
  let D := scaleThreeShellPrefix A T
  let K := scaleThreeRipsComplex D
  let K' := scaleThreeShellTrimComplex A D
  let e := scaleThreeShellPrefixLinkIso hTA hT
  let j : LinkVertex K' a ≃ LinkVertex K a :=
    ⟨fun v => ⟨v.val, v.prop.1, v.prop.2.1⟩,
      fun v => ⟨v.val, v.prop.1, v.prop.2,
        scaleThreeShellTrim_small (lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp))⟩,
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨j.trans e.toEquiv, fun F => ?_⟩
  let V := F.image (Subtype.val : LinkVertex K' a → D)
  have heF : (F.map (j.trans e.toEquiv).toEmbedding).image Subtype.val =
      V.image (fun v => v.val ∆ T) := by
    rw [Finset.map_eq_image, Finset.image_image]
    change _ = (F.image (Subtype.val : LinkVertex K' a → D)).image _
    rw [Finset.image_image]
    rfl
  have heA : F.map (j.trans e.toEquiv).toEmbedding ∈ scaleThreeRipsComplex (scaleThreeShellTripleLink A T) ↔
      F.Nonempty ∧ insert a V ∈ K := by
    have h := e.map_face_iff (F.map j.toEmbedding)
    rw [Finset.map_map] at h
    change _ ↔ (F.map j.toEmbedding).Nonempty ∧
      insert a ((F.map j.toEmbedding).image (Subtype.val : LinkVertex K a → D)) ∈ K at h
    have hV : (F.map j.toEmbedding).image (Subtype.val : LinkVertex K a → D) = V := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rwa [hV, Finset.map_nonempty] at h
  change (_ ∈ scaleThreeRipsComplex (scaleThreeShellTripleLink A T) ∧
    scaleThreeShellTripleTrim A T (F.map (j.trans e.toEquiv).toEmbedding)) ↔
      F.Nonempty ∧ insert a V ∈ K ∧ scaleThreeShellTrim A (insert a V)
  rw [heA, ← and_assoc]
  refine and_congr_right (fun h => ?_)
  unfold scaleThreeShellTripleTrim
  rw [heF]
  exact (scaleThreeShellTrim_apex_iff hTA hT h.2).symm


private def scaleThreeShellWithTriples (A : Finset α) (S : Finset (Finset α)) : Set (Finset α) :=
  {F | F ⊆ A ∧ F.Nonempty ∧ (F.card ≤ 2 ∨ F ∈ S)}

omit [Fintype α] in
private theorem scaleThreeShellWithTriples_stage {S : Finset (Finset α)} {T : Finset α}
    (hS : S ⊆ A.powersetCard 3)
    (hlower : ∀ T ∈ S, ∀ U ∈ A.powersetCard 3,
      scaleThreeFiltrationKey U < scaleThreeFiltrationKey T → U ∈ S)
    (ht : T ∈ S) (hMax : ∀ U ∈ S, scaleThreeFiltrationKey U ≤ scaleThreeFiltrationKey T) :
    scaleThreeShellWithTriples A (S.erase T) = scaleThreeShellEarlier A T ∧
      scaleThreeShellWithTriples A S = scaleThreeShellPrefix A T := by
  have htCard := (Finset.mem_powersetCard.mp (hS ht)).2
  constructor
  · ext U
    change (U ⊆ A ∧ U.Nonempty ∧ (U.card ≤ 2 ∨ U ∈ S.erase T)) ↔
      (U ∈ scaleThreeLinkDeletionShell A ∧ scaleThreeFiltrationKey U < scaleThreeFiltrationKey T)
    constructor
    · rintro ⟨huA, huN, hu | hu⟩
      · exact ⟨⟨huA, huN, hu.trans (by decide)⟩,
          scaleThreeFiltrationKey_lt_of_card_lt (by omega)⟩
      · obtain ⟨huT, huS⟩ := Finset.mem_erase.mp hu
        have hd := (Finset.mem_powersetCard.mp (hS huS)).2
        exact ⟨⟨huA, huN, hd.le⟩,
          lt_of_le_of_ne (hMax U huS) (fun he => huT (scaleThreeFiltrationKey_injective he))⟩
    · rintro ⟨⟨huA, huN, huCard⟩, hu⟩
      refine ⟨huA, huN, ?_⟩
      by_cases h : U.card ≤ 2
      · exact Or.inl h
      · exact Or.inr (Finset.mem_erase.mpr
          ⟨fun he => (lt_irrefl _) (he ▸ hu),
          hlower T ht U (Finset.mem_powersetCard.mpr ⟨huA, by omega⟩) hu⟩)
  · ext U
    change (U ⊆ A ∧ U.Nonempty ∧ (U.card ≤ 2 ∨ U ∈ S)) ↔
      (U ∈ scaleThreeLinkDeletionShell A ∧ scaleThreeFiltrationKey U ≤ scaleThreeFiltrationKey T)
    constructor
    · rintro ⟨huA, huN, hu | hu⟩
      · exact ⟨⟨huA, huN, hu.trans (by decide)⟩,
          (scaleThreeFiltrationKey_lt_of_card_lt (by omega)).le⟩
      · exact ⟨⟨huA, huN, (Finset.mem_powersetCard.mp (hS hu)).2.le⟩, hMax U hu⟩
    · rintro ⟨⟨huA, huN, huCard⟩, hu⟩
      refine ⟨huA, huN, ?_⟩
      rcases lt_or_eq_of_le hu with h | he
      · by_cases h2 : U.card ≤ 2
        · exact Or.inl h2
        · exact Or.inr (hlower T ht U (Finset.mem_powersetCard.mpr ⟨huA, by omega⟩) h)
      · exact Or.inr (scaleThreeFiltrationKey_injective he ▸ ht)

private theorem scaleThreeShellWithTriples_empty_contractible {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    ContractibleSpace (geometricRealization (scaleThreeRipsComplex (scaleThreeShellWithTriples A ∅))) := by
  obtain ⟨x, hx⟩ := hA
  let v : scaleThreeShellWithTriples A ∅ :=
    ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.singleton_nonempty _, Or.inl (by simp)⟩
  exact scaleThreeRips_contractible_of_center v (fun z => by
    have h : z.val.card ≤ 2 := z.prop.2.2.resolve_right (Finset.notMem_empty _)
    have hd := dist_add_inter ({x} : Finset (Fin n)) z.val
    change ({x} ∆ z.val).card ≤ 3
    rw [Finset.card_singleton] at hd
    omega)

private theorem scaleThreeDeletionShell_bouquet_aux {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty)
    (S : Finset (Finset (Fin n))) (hS : S ⊆ A.powersetCard 3)
    (hlower : ∀ T ∈ S, ∀ U ∈ A.powersetCard 3,
      scaleThreeFiltrationKey U < scaleThreeFiltrationKey T → U ∈ S) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeShellWithTriples A S)) ≃ₕ
      SphereBouquet 6 (∑ T ∈ S, scaleThreeShellTripleSphereCount A T)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · let := scaleThreeShellWithTriples_empty_contractible A hA
      rw [Finset.sum_empty]
      exact ContractibleSpace.hequiv_unit _
    · obtain ⟨T, ht, hMax⟩ := Finset.exists_max_image S scaleThreeFiltrationKey hn
      obtain ⟨htA, htCard⟩ := Finset.mem_powersetCard.mp (hS ht)
      let R := S.erase T
      have hR : R ⊂ S := Finset.erase_ssubset ht
      obtain ⟨e⟩ := ih R hR (hR.le.trans hS) (fun U hU V hV hv => by
        have hUS := Finset.mem_of_mem_erase hU
        refine Finset.mem_erase.mpr ⟨fun h => ?_, hlower U hUS V hV hv⟩
        subst V
        exact (not_lt_of_ge (hMax U hUS)) hv)
      obtain ⟨hE, hP⟩ := scaleThreeShellWithTriples_stage hS hlower ht hMax
      have hsum : (∑ U ∈ S, scaleThreeShellTripleSphereCount A U) =
          (∑ U ∈ R, scaleThreeShellTripleSphereCount A U) + scaleThreeShellTripleSphereCount A T := by
        rw [← Finset.sum_erase_add _ _ ht]
      rw [hE] at e
      rw [hP, hsum]
      exact scaleThreeDeletionShell_stage htA htCard _ e

private theorem scaleThreeShellTripleSphereCount_sum (A : Finset α) :
    (∑ T ∈ A.powersetCard 3, scaleThreeShellTripleSphereCount A T) = A.card.choose 4 := by
  let L := (A.powersetCard 3).sigma fun T => A.filter fun j => ∀ t ∈ T, j < t
  rw [← Finset.card_powersetCard]
  have hL : L.card = ∑ T ∈ A.powersetCard 3, scaleThreeShellTripleSphereCount A T :=
    Finset.card_sigma _ _
  rw [← hL]
  apply Finset.card_bij (fun p _ => insert p.2 p.1)
  · intro p hp
    obtain ⟨hT, hJ⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hTA, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨hjA, hjT⟩ := Finset.mem_filter.mp hJ
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hjA hTA,
      by rw [Finset.card_insert_of_notMem (fun h => (lt_irrefl _) (hjT p.2 h)), hTcard]⟩
  · intro p hp q hq he
    obtain ⟨_, hpJ⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_, hqJ⟩ := Finset.mem_sigma.mp hq
    have hp' := (Finset.mem_filter.mp hpJ).2
    have hq' := (Finset.mem_filter.mp hqJ).2
    have hpq : p.2 ≤ q.2 :=
      (Finset.mem_insert.mp (he.symm ▸ Finset.mem_insert_self q.2 q.1)).elim
        (fun h => h.ge) (fun h => (hp' q.2 h).le)
    have hqp : q.2 ≤ p.2 :=
      (Finset.mem_insert.mp (he ▸ Finset.mem_insert_self p.2 p.1)).elim
        (fun h => h.ge) (fun h => (hq' p.2 h).le)
    have hj : p.2 = q.2 := le_antisymm hpq hqp
    have hT := congrArg (fun F : Finset α => F.erase p.2) he
    rw [Finset.erase_insert (fun h => (lt_irrefl _) (hp' p.2 h)), hj,
      Finset.erase_insert (fun h => (lt_irrefl _) (hq' q.2 h))] at hT
    cases p
    cases q
    cases hT
    cases hj
    rfl
  · intro Q hQ
    obtain ⟨hqA, hqCard⟩ := Finset.mem_powersetCard.mp hQ
    have hn : Q.Nonempty := Finset.card_pos.mp (by omega)
    let j := Q.min' hn
    have hjQ : j ∈ Q := Q.min'_mem hn
    let T := Q.erase j
    have htA : T ⊆ A := (Finset.erase_subset _ _).trans hqA
    have hT : T.card = 3 := by
      change (Q.erase j).card = 3
      rw [Finset.card_erase_of_mem hjQ, hqCard]
    refine ⟨⟨T, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨htA, hT⟩,
      Finset.mem_filter.mpr ⟨hqA hjQ, ?_⟩⟩, Finset.insert_erase hjQ⟩
    intro t ht
    exact (Q.min'_le t (Finset.mem_of_mem_erase ht)).lt_of_ne (Finset.ne_of_mem_erase ht).symm

omit [Fintype α] in
private theorem scaleThreeShellWithTriples_all (A : Finset α) :
    scaleThreeShellWithTriples A (A.powersetCard 3) = scaleThreeLinkDeletionShell A := by
  ext T
  change (T ⊆ A ∧ T.Nonempty ∧ (T.card ≤ 2 ∨ T ∈ A.powersetCard 3)) ↔
    (T ⊆ A ∧ T.Nonempty ∧ T.card ≤ 3)
  constructor
  · rintro ⟨htA, hn, h | h⟩
    · exact ⟨htA, hn, by omega⟩
    · exact ⟨htA, hn, (Finset.mem_powersetCard.mp h).2.le⟩
  · rintro ⟨htA, hn, h⟩
    by_cases h2 : T.card ≤ 2
    · exact ⟨htA, hn, Or.inl h2⟩
    · exact ⟨htA, hn, Or.inr (Finset.mem_powersetCard.mpr ⟨htA, by omega⟩)⟩

/-- The deletion shell is a bouquet of six-spheres indexed in number by the
four-element subsets of its ground set. -/
theorem scaleThreeLinkDeletionShell_bouquet {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)) ≃ₕ
      SphereBouquet 6 (A.card.choose 4)) := by
  have he := scaleThreeShellWithTriples_all A
  have h := scaleThreeDeletionShell_bouquet_aux A hA (A.powersetCard 3) Finset.Subset.rfl (fun _ _ _ h _ => h)
  rw [he, scaleThreeShellTripleSphereCount_sum] at h
  exact h

private theorem scaleThreeShellTrim_stage {n : ℕ} {A T : Finset (Fin n)} (hTA : T ⊆ A)
    (hT : T.card = 3)
    (hOld : ContractibleSpace (geometricRealization (scaleThreeShellTrimComplex A (scaleThreeShellEarlier A T)))) :
    ContractibleSpace (geometricRealization (scaleThreeShellTrimComplex A (scaleThreeShellPrefix A T))) := by
  let K := scaleThreeShellTrimComplex A (scaleThreeShellPrefix A T)
  let a := scaleThreeShellApex hTA hT
  let X := geometricRealization (vertexDeletion K a)
  let L := geometricRealization (vertexLink K a)
  let := hOld
  let : ContractibleSpace X :=
    (realizationHomeomorphOfIso (scaleThreeShellTrimDeletionIso hTA hT)).contractibleSpace
  let : ContractibleSpace (realizationOnFaces (scaleThreeRipsComplex (scaleThreeShellTripleLink A T))
    (scaleThreeShellTripleTrim A T)) := scaleThreeShellTripleTrim_contractible hTA hT
  let : ContractibleSpace (geometricRealization
      (scaleThreeShellTripleTrimComplex A T hT (scaleThreeShellTripleLink A T))) :=
    (faceRestrictedComplexRealizationHomeomorph _ _ _ _).contractibleSpace
  let : ContractibleSpace L :=
    (realizationHomeomorphOfIso (scaleThreeShellTrimLinkIso hTA hT)).contractibleSpace
  let eOld := (ContractibleSpace.hequiv_unit X).some
  let f := vertexLinkInclusion K a
  have hf : eOld.toFun.comp f = ContinuousMap.const L () := Subsingleton.elim _ _
  let eCone : StandardMappingCone f ≃ₕ ConeSuspension L := by
    change StandardMappingCone f ≃ₕ StandardMappingCone (ContinuousMap.const L ())
    rw [← hf]
    exact mappingConeTargetHomotopyEquiv f eOld
  let eSusp := coneSuspensionHomotopyEquiv (ContractibleSpace.hequiv_unit L).some
  exact ((deletionLinkMappingConeHomeomorph K a).symm.toHomotopyEquiv.trans
    (eCone.trans eSusp)).contractibleSpace

private theorem scaleThreeShellTrim_contractible_aux {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty)
    (S : Finset (Finset (Fin n))) (hS : S ⊆ A.powersetCard 3)
    (hlower : ∀ T ∈ S, ∀ U ∈ A.powersetCard 3,
      scaleThreeFiltrationKey U < scaleThreeFiltrationKey T → U ∈ S) :
    ContractibleSpace (geometricRealization (scaleThreeShellTrimComplex A (scaleThreeShellWithTriples A S))) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · let D := scaleThreeShellWithTriples A ∅
      let K := scaleThreeRipsComplex D
      let : ContractibleSpace (geometricRealization K) := scaleThreeShellWithTriples_empty_contractible A hA
      have hAll (x : geometricRealization K) : scaleThreeShellTrim A x.val.weights.support := by
        intro T hT j _ _ hsub
        obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp (hsub (Finset.mem_insert_self T (scaleThreeShellSixFacet T j)))
        have hsmall : v.val.card ≤ 2 := v.prop.2.2.resolve_right (Finset.notMem_empty _)
        rw [hEq, (Finset.mem_powersetCard.mp hT).2] at hsmall
        omega
      let e : geometricRealization (scaleThreeShellTrimComplex A D) ≃ₜ geometricRealization K :=
        ⟨⟨fun x => ⟨x.val, x.prop.1⟩, fun x => ⟨x.val, x.prop, hAll x⟩,
          fun _ => rfl, fun _ => rfl⟩,
          continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
      exact e.contractibleSpace
    · obtain ⟨T, ht, hMax⟩ := Finset.exists_max_image S scaleThreeFiltrationKey hn
      obtain ⟨htA, htCard⟩ := Finset.mem_powersetCard.mp (hS ht)
      let R := S.erase T
      have hR : R ⊂ S := Finset.erase_ssubset ht
      have hOld := ih R hR (hR.le.trans hS) (fun U hU V hV hv => by
        have hUS := Finset.mem_of_mem_erase hU
        refine Finset.mem_erase.mpr ⟨fun h => ?_, hlower U hUS V hV hv⟩
        subst V
        exact (not_lt_of_ge (hMax U hUS)) hv)
      obtain ⟨hE, hP⟩ := scaleThreeShellWithTriples_stage hS hlower ht hMax
      change ContractibleSpace (geometricRealization
        (scaleThreeShellTrimComplex A (scaleThreeShellWithTriples A (S.erase T)))) at hOld
      rw [hE] at hOld
      rw [hP]
      exact scaleThreeShellTrim_stage htA htCard hOld

/-- Deleting the marked six-simplex interiors from the deletion shell
leaves a contractible realization. -/
theorem scaleThreeLinkDeletionShell_trim_contractible {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    ContractibleSpace (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
      (scaleThreeShellTrim A)) := by
  have hc := scaleThreeShellTrim_contractible_aux A hA (A.powersetCard 3) Finset.Subset.rfl (fun _ _ _ h _ => h)
  rw [scaleThreeShellWithTriples_all] at hc
  exact (faceRestrictedComplexRealizationHomeomorph _ _ _ _).contractibleSpace_iff.mp hc


omit [Fintype α] in
private theorem scaleThreeTranslatedLink_vertex_bound {X : Finset α}
    (hX : X ∈ scaleThreeTranslatedLink A) : X.Nonempty ∧ X.card ≤ 3 := by
  rcases hX with h | ⟨j, hj, P, hP, rfl, h⟩
  · exact h.2
  · refine ⟨Finset.insert_nonempty _ _, ?_⟩
    rw [Finset.card_insert_of_notMem (fun hjP => hj (hP hjP))]
    rcases h with h | ⟨_, _, _, rfl⟩
    · omega
    · simp

omit [Fintype α] in
private theorem scaleThreeShellSevenFacet_inside {T X : Finset α} (hT : T ⊆ A) (hj : j ∈ A)
    (hX : X ∈ scaleThreeShellSevenFacet T j) : X ⊆ A := by
  rcases Finset.mem_insert.mp hX with rfl | h
  · exact hT
  · obtain ⟨P, hPT, _, _, rfl⟩ := mem_scaleThreeShellSixFacet.mp h
    exact Finset.insert_subset hj (hPT.trans hT)

omit [Fintype α] in
private theorem scaleThreeShellTrim_of_new (A : Finset α) {j : α} (hj : j ∉ A)
    (F : Finset (scaleThreeLinkThroughLayer A j)) (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
    (hv : ∃ v ∈ F, j ∈ v.val) : scaleThreeShellTrim A F := by
  intro T hT i hi hiT hsub
  have ⟨hTA, hTcard⟩ := Finset.mem_powersetCard.mp hT
  have hiN : i ∉ T := fun h => (lt_irrefl _) (hiT i h)
  have he := scaleThreeShellSevenFacet_maximal hTcard hiN
    (fun X (hX : X ∈ scaleThreeLinkThroughLayer A j) => scaleThreeTranslatedLink_vertex_bound hX.1) hF hsub
  obtain ⟨v, hv, hjv⟩ := hv
  have hh : v.val ∈ scaleThreeShellSevenFacet T i := he ▸ Finset.mem_image_of_mem Subtype.val hv
  exact hj (scaleThreeShellSevenFacet_inside hTA hi hh hjv)

/-- The translated link with the specified six-simplex interiors removed
has the homotopy type of the counted bouquet of three-spheres. -/
theorem scaleThreeTranslatedLink_trim_bouquet {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A)) (scaleThreeShellTrim A) ≃ₕ
      SphereBouquet 3 (scaleThreeTranslatedLinkSphereCount A)) := by
  let : ContractibleSpace (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
      (fun F => scaleThreeShellAvoids A (F.image Subtype.val))) := scaleThreeLinkDeletionShell_trim_contractible A hA
  have hSmall (F : Finset (Finset (Fin n))) (hF : F.card ≤ 4) : scaleThreeShellAvoids A F := by
    intro T hT j _ hj h
    have hc := Finset.card_le_card h
    rw [scaleThreeShellSevenFacet_card (Finset.mem_powersetCard.mp hT).2 (fun h => (lt_irrefl _) (hj _ h))] at hc
    omega
  obtain ⟨e⟩ := scaleThreeTranslatedLink_mixedWedge_of_deletionShell_onFaces A (scaleThreeShellAvoids A)
    (fun {_ _} h hs T hT i hi hiT h' => h T hT i hi hiT (h'.trans hs)) hSmall (fun _ => scaleThreeShellTrim_of_new A) 0
    (ContractibleSpace.hequiv_unit _).some
  exact ⟨e.trans (pointedWedgeUnitHomeomorph (sphereBouquetBasepoint 3
    (scaleThreeTranslatedLinkSphereCount A))).toHomotopyEquiv⟩

/-- The full link at a nonempty stage of the full-cube filtration is the
wedge of the counted six- and three-sphere bouquets. -/
theorem scaleThreeTranslatedLink_mixedWedge {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeTranslatedLink A)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 (A.card.choose 4))
        (sphereBouquetBasepoint 3 (scaleThreeTranslatedLinkSphereCount A))) :=
  (scaleThreeLinkDeletionShell_bouquet A hA).elim
    (scaleThreeTranslatedLink_mixedWedge_of_deletionShell A (A.card.choose 4))

/-- A null attaching map adds the two sphere counts of its suspended link
to the preceding full-cube stage. -/
theorem scaleThreePrefix_mixedWedge_step {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty)
    (a b : ℕ)
    (eOld : geometricRealization (scaleThreeRipsComplex (scaleThreeEarlierFamily A)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 7 a) (sphereBouquetBasepoint 4 b))
    (hf : (vertexLinkInclusion (scaleThreeRipsComplex (scaleThreePrefix A))
      (scaleThreePrefixApex A)).Nullhomotopic) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 7 (a + A.card.choose 4))
        (sphereBouquetBasepoint 4 (b + scaleThreeTranslatedLinkSphereCount A))) := by
  let K := scaleThreeRipsComplex (scaleThreePrefix A)
  let v := scaleThreePrefixApex A
  obtain ⟨eLink⟩ := scaleThreeTranslatedLink_mixedWedge A hA
  let eL := (realizationHomotopyEquivOfIso (scaleThreePrefixLinkIso A)).trans eLink
  let eX := (realizationHomotopyEquivOfIso (scaleThreePrefixDeletionIso A)).trans eOld
  let eCone := mappingConeMixedBouquetModelEquiv (vertexLinkInclusion K v) 6 3
    a b (A.card.choose 4) (scaleThreeTranslatedLinkSphereCount A) eX eL hf
  exact ⟨(deletionLinkMappingConeHomeomorph K v).symm.toHomotopyEquiv.trans eCone⟩

omit [Fintype α] in
private theorem scaleThreeLinkLayerSphereCount_eq_zero_of_card_le_three
    (A : Finset α) (j : α) (hA : A.card ≤ 3) : scaleThreeLinkLayerSphereCount A j = 0 := by
  unfold scaleThreeLinkLayerSphereCount
  split
  · rename_i h
    obtain ⟨x, hx⟩ := h.2
    have hsub : A.filter (· < j) ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro he
      have h := Finset.mem_filter.mp (he.symm ▸ (Finset.mem_filter.mp hx).1)
      exact h.2.asymm (Finset.mem_filter.mp hx).2
    exact Nat.choose_eq_zero_of_lt ((Finset.card_lt_card hsub).trans_le hA)
  · rfl

theorem scaleThreeTranslatedLinkSphereCount_eq_zero_of_card_le_three {n : ℕ}
    (A : Finset (Fin n)) (hA : A.card ≤ 3) : scaleThreeTranslatedLinkSphereCount A = 0 :=
  Finset.sum_eq_zero fun j _ => scaleThreeLinkLayerSphereCount_eq_zero_of_card_le_three A j hA

/-- The finite prefix adds exactly its new vertex to the preceding family. -/
theorem scaleThreePrefix_toFinset_eq_insert {n : ℕ} (A : Finset (Fin n)) :
    (scaleThreePrefix A).toFinset = insert A (scaleThreeEarlierFamily A).toFinset := by
  ext B
  simp [scaleThreePrefix_eq_insert, Finset.mem_insert]

/-- Above the size-three stage the preceding family has a last vertex. -/
theorem scaleThreeEarlierFamily_prefix_predecessor {n : ℕ} {A : Finset (Fin n)}
    (hA : 4 ≤ A.card) :
    ∃ B ∈ scaleThreeEarlierFamily A, scaleThreePrefix B = scaleThreeEarlierFamily A := by
  have hn : (scaleThreeEarlierFamily A).toFinset.Nonempty := by
    refine ⟨∅, Set.mem_toFinset.mpr ?_⟩
    apply scaleThreeFiltrationKey_lt_of_card_lt
    rw [Finset.card_empty]
    omega
  obtain ⟨B, hB, hMax⟩ := Finset.exists_max_image (scaleThreeEarlierFamily A).toFinset
    scaleThreeFiltrationKey hn
  have hBA : B ∈ scaleThreeEarlierFamily A := Set.mem_toFinset.mp hB
  refine ⟨B, hBA, ?_⟩
  ext C
  change scaleThreeFiltrationKey C ≤ scaleThreeFiltrationKey B ↔
    scaleThreeFiltrationKey C < scaleThreeFiltrationKey A
  exact ⟨fun h => lt_of_le_of_lt h hBA, fun h => hMax C (Set.mem_toFinset.mpr h)⟩

/-- Every prefix through a set of size at most three is coned at the empty vertex. -/
theorem scaleThreePrefix_small_contractible {n : ℕ} (A : Finset (Fin n)) (hsmall : A.card ≤ 3) :
    ContractibleSpace (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A))) := by
  let v : scaleThreePrefix A := ⟨∅, by
    change scaleThreeFiltrationKey (∅ : Finset (Fin n)) ≤ scaleThreeFiltrationKey A
    by_cases h : A = ∅
    · subst A
      exact le_rfl
    · exact (scaleThreeFiltrationKey_lt_of_card_lt (A := (∅ : Finset (Fin n))) (B := A) (by
        rw [Finset.card_empty]
        exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))).le⟩
  apply scaleThreeRips_contractible_of_center v
  intro x
  change ((⊥ : Finset (Fin n)) ∆ x.val).card ≤ 3
  rw [bot_symmDiff]
  exact (scaleThreeFiltrationKey_card_le x.prop).trans hsmall

/-- The prefix through the top Boolean vertex is the full cube. -/
theorem scaleThreePrefix_univ {n : ℕ} : scaleThreePrefix (Finset.univ : Finset (Fin n)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro B
  change scaleThreeFiltrationKey B ≤ scaleThreeFiltrationKey (Finset.univ : Finset (Fin n))
  rcases (Finset.subset_univ B).eq_or_ssubset with rfl | hB
  · exact le_rfl
  · exact (scaleThreeFiltrationKey_lt_of_card_lt (Finset.card_lt_card hB)).le

/-- The full-cube prefix induction from the nullity of each attaching map
when the preceding stage has its mixed-bouquet model. -/
theorem scaleThreePrefix_mixedWedge_of_null {n : ℕ}
    (hNull : ∀ (A : Finset (Fin n)) (a b : ℕ), 4 ≤ A.card →
      (geometricRealization (scaleThreeRipsComplex (scaleThreeEarlierFamily A)) ≃ₕ
        PointedWedge (sphereBouquetBasepoint 7 a) (sphereBouquetBasepoint 4 b)) →
      (vertexLinkInclusion (scaleThreeRipsComplex (scaleThreePrefix A))
        (scaleThreePrefixApex A)).Nullhomotopic)
    (A : Finset (Fin n)) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A)) ≃ₕ
      PointedWedge
        (sphereBouquetBasepoint 7 (∑ B ∈ (scaleThreePrefix A).toFinset, B.card.choose 4))
        (sphereBouquetBasepoint 4 (∑ B ∈ (scaleThreePrefix A).toFinset, scaleThreeTranslatedLinkSphereCount B))) := by
  induction A using (measure (fun A : Finset (Fin n) => (scaleThreePrefix A).toFinset.card)).wf.induction with
  | h A ih =>
    by_cases hA : 4 ≤ A.card
    · obtain ⟨B, hBA, hEq⟩ := scaleThreeEarlierFamily_prefix_predecessor hA
      have hnot : A ∉ (scaleThreeEarlierFamily A).toFinset := by
        intro h
        have he : A ∈ scaleThreeEarlierFamily A := Set.mem_toFinset.mp h
        exact (lt_irrefl (scaleThreeFiltrationKey A)) he
      have hlt : (scaleThreePrefix B).toFinset.card < (scaleThreePrefix A).toFinset.card := by
        rw [hEq, scaleThreePrefix_toFinset_eq_insert, Finset.card_insert_of_notMem hnot]
        omega
      obtain ⟨eOld⟩ := ih B hlt
      rw [hEq] at eOld
      rw [scaleThreePrefix_toFinset_eq_insert, Finset.sum_insert hnot, Finset.sum_insert hnot]
      rw [Nat.add_comm (A.card.choose 4), Nat.add_comm (scaleThreeTranslatedLinkSphereCount A)]
      exact scaleThreePrefix_mixedWedge_step A (Finset.card_pos.mp (by omega))
        _ _ eOld (hNull A _ _ hA eOld)
    · have hsmall : A.card ≤ 3 := by omega
      have hCard {B : Finset (Fin n)} (hB : B ∈ (scaleThreePrefix A).toFinset) : B.card ≤ 3 :=
        (scaleThreeFiltrationKey_card_le (Set.mem_toFinset.mp hB)).trans hsmall
      let : ContractibleSpace (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A))) :=
        scaleThreePrefix_small_contractible A hsmall
      obtain ⟨e⟩ := ContractibleSpace.hequiv_unit
        (geometricRealization (scaleThreeRipsComplex (scaleThreePrefix A)))
      have h7 : (∑ B ∈ (scaleThreePrefix A).toFinset, B.card.choose 4) = 0 :=
        Finset.sum_eq_zero fun _ h => Nat.choose_eq_zero_of_lt (by have := hCard h; omega)
      have h4 : (∑ B ∈ (scaleThreePrefix A).toFinset, scaleThreeTranslatedLinkSphereCount B) = 0 :=
        Finset.sum_eq_zero fun B h => scaleThreeTranslatedLinkSphereCount_eq_zero_of_card_le_three B (hCard h)
      rw [h7, h4]
      exact ⟨e.trans (pointedWedgeUnitHomeomorph ()).symm.toHomotopyEquiv⟩

/-- The full cube with both sphere counts, conditional on the nullity of the
actual prefix attaching maps in the preceding mixed-bouquet stages. -/
theorem scaleThreeFullCube_mixedWedge_of_null {n : ℕ}
    (hNull : ∀ (A : Finset (Fin n)) (a b : ℕ), 4 ≤ A.card →
      (geometricRealization (scaleThreeRipsComplex (scaleThreeEarlierFamily A)) ≃ₕ
        PointedWedge (sphereBouquetBasepoint 7 a) (sphereBouquetBasepoint 4 b)) →
      (vertexLinkInclusion (scaleThreeRipsComplex (scaleThreePrefix A))
        (scaleThreePrefixApex A)).Nullhomotopic) :
    Nonempty (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset (Fin n)))) ≃ₕ
      PointedWedge
        (sphereBouquetBasepoint 4 (∑ B : Finset (Fin n), scaleThreeTranslatedLinkSphereCount B))
        (sphereBouquetBasepoint 7 (∑ B : Finset (Fin n), B.card.choose 4))) := by
  have h := scaleThreePrefix_mixedWedge_of_null hNull (Finset.univ : Finset (Fin n))
  have hFin : (scaleThreePrefix (Finset.univ : Finset (Fin n))).toFinset = Finset.univ := by
    ext B
    simp only [Set.mem_toFinset, scaleThreePrefix_univ, Set.mem_univ, Finset.mem_univ]
  rw [hFin, scaleThreePrefix_univ] at h
  obtain ⟨e⟩ := h
  exact ⟨e.trans (pointedWedgeCommBasedHomeomorph _ _).toHomeomorph.toHomotopyEquiv⟩

/-- Deleting the all-positive facet of a cross-polytope leaves a
contractible realization. Its remaining faces are the star cluster of
the opposite facet. -/
theorem crossPolytope_withoutPositiveFacet_contractible (d : ℕ) :
    let G := crossPolytopeGraph d
    let F := (Finset.univ : Finset (Fin (d + 1))).image fun i => (i, true)
    ContractibleSpace (realizationOnFaces (cliqueComplex G) (fun S => ¬ F ⊆ S)) := by
  let G := crossPolytopeGraph d
  let F : Finset (Fin (d + 1) × Bool) :=
    (Finset.univ : Finset (Fin (d + 1))).image fun i => (i, true)
  let O : Set (Fin (d + 1) × Bool) := {v | v.2 = false}
  have hold {v w : Fin (d + 1) × Bool} (hv : v ∈ O) (hw : w ∈ O) (h : v ≠ w) : G.Adj v w :=
    fun he => h (Prod.ext he (hv.trans hw.symm))
  have hEq : Set.ofPred (fun x : geometricRealization (cliqueComplex G) => ¬ F ⊆ x.val.weights.support) =
      Set.ofPred (fun x : geometricRealization (cliqueComplex G) =>
        starClusterFace G O x.val.weights.support) := by
    ext x
    change (¬ F ⊆ x.val.weights.support) ↔ starClusterFace G O x.val.weights.support
    constructor
    · intro hn
      by_cases h : ∃ v ∈ x.val.weights.support, v ∈ O
      · obtain ⟨v, hv, ho⟩ := h
        exact ⟨v, ho, by simpa only [Finset.insert_eq_of_mem hv] using x.prop.2⟩
      · obtain ⟨v, hvF, hv⟩ := Finset.not_subset.mp hn
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvF
        refine ⟨(i, false), rfl, ?_⟩
        rw [Finset.coe_insert, G.isClique_insert]
        refine ⟨x.prop.2, fun w hw _ => ?_⟩
        change i ≠ w.1
        intro he
        have hwt : w.2 = true := by
          cases hW : w.2
          · exact (h ⟨w, hw, hW⟩).elim
          · rfl
        exact hv ((Prod.ext he.symm hwt : w = (i, true)) ▸ hw)
    · rintro ⟨v, hv, hc⟩ hFS
      have hpos : (v.1, true) ∈ x.val.weights.support :=
        hFS (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hne : v ≠ (v.1, true) := by
        intro he
        change v.2 = false at hv
        rw [he] at hv
        contradiction
      exact (hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hpos) hne) rfl
  obtain ⟨e⟩ := starClusterRealizationEquiv (G := G) (O := O) (fun U _ _ h => by
    obtain ⟨v, hv, hc⟩ := h
    exact ⟨v, hv, hc, fun w hw _ => (eq_or_ne w v).imp id (fun h => hold hv hw h.symm)⟩)
  let v : O := ⟨(0, false), rfl⟩
  let : ContractibleSpace (geometricRealization (cliqueComplex (G.induce O))) :=
    cliqueRealization_contractible _ (fun x _ y _ h => hold x.prop y.prop (fun he => h (Subtype.ext he))) v
  exact ((Homeomorph.setCongr hEq).toHomotopyEquiv.trans e).contractibleSpace


/-- Removing the interior of any facet of the cross-polytope sphere leaves
a contractible realization. -/
theorem crossPolytope_withoutFacet_contractible (d : ℕ) {F : Finset (Fin (d + 1) × Bool)}
    (hF : F ∈ cliqueComplex (crossPolytopeGraph d)) (hcard : F.card = d + 1) :
    ContractibleSpace (realizationOnFaces (cliqueComplex (crossPolytopeGraph d)) (fun S => ¬ F ⊆ S)) := by
  obtain ⟨g, hg⟩ := crossPolytopeFacet_normalizingIso d hF hcard
  let G := crossPolytopeGraph d
  let e := cliqueComplexIsoOfGraphIso g
  let U := (Finset.univ : Finset (Fin (d + 1))).image fun i => (i, true)
  have he : U.image g = F := by
    rw [Finset.image_image]
    exact hg
  let e' := realizationOnFacesHomeomorphOfIso e (fun S => ¬ U ⊆ S) (fun S => ¬ F ⊆ S)
    (fun S => by
      change (¬ U ⊆ S) ↔ ¬ F ⊆ S.image g
      rw [← he, Finset.image_subset_image_iff g.injective])
  let : ContractibleSpace (realizationOnFaces (cliqueComplex G) (fun S => ¬ U ⊆ S)) :=
    crossPolytope_withoutPositiveFacet_contractible d
  exact e'.symm.contractibleSpace

/-- The complement of a facet interior in an induced cross-polytope is
contractible when realized inside a larger complex. -/
theorem realizationOnFaces_crossPolytope_withoutFacet_contractible
    {V : Type*} [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (e : Fin (d + 1) × Bool ↪ V)
    (hFaces : ∀ F, F.image e ∈ K ↔ F ∈ cliqueComplex (crossPolytopeGraph d))
    {U : Finset V} (hU : U ∈ K) (hCard : U.card = d + 1)
    (hRange : (U : Set V) ⊆ Set.range e) :
    ContractibleSpace (realizationOnFaces K (fun F => (F : Set V) ⊆ Set.range e ∧ ¬ U ⊆ F)) := by
  let S := (Finset.univ : Finset (Fin (d + 1) × Bool)).filter fun v => e v ∈ U
  have he : S.image e = U := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hv).2
    · intro hx
      obtain ⟨v, rfl⟩ := hRange hx
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hc : S.card = d + 1 := by rw [← Finset.card_image_of_injective S e.injective, he, hCard]
  have hS : S ∈ cliqueComplex (crossPolytopeGraph d) := (hFaces S).mp (he.symm ▸ hU)
  let : ContractibleSpace (realizationOnFaces (cliqueComplex (crossPolytopeGraph d)) (fun F => ¬ S ⊆ F)) :=
    crossPolytope_withoutFacet_contractible d hS hc
  let j := realizationMap e (fun F hF => (hFaces F).mpr hF)
  let E := (isEmbedding_realizationMap e e.injective (fun F hF => (hFaces F).mpr hF)).toHomeomorph
  have hSet : Set.range j = {x : geometricRealization K | (x.val.weights.support : Set V) ⊆ Set.range e} := by
    ext x
    exact realizationMap_range_iff e e.injective hFaces x
  let T := E.trans (Homeomorph.setCongr hSet)
  let R := T.subtype (p := fun x => ¬ S ⊆ x.val.weights.support)
    (q := fun x => ¬ U ⊆ x.val.val.weights.support) (fun x => by
      change (¬ S ⊆ x.val.weights.support) ↔ ¬ U ⊆ (j x).val.weights.support
      rw [← he, realizationMap_support, Finset.image_subset_image_iff e.injective])
  let J : {x : {x : geometricRealization K | (x.val.weights.support : Set V) ⊆ Set.range e} //
        ¬ U ⊆ x.val.val.weights.support} ≃ₜ
      realizationOnFaces K (fun F => (F : Set V) ⊆ Set.range e ∧ ¬ U ⊆ F) :=
    ⟨⟨fun x => ⟨x.val.val, x.val.prop, x.prop⟩, fun x => ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩,
      fun _ => rfl, fun _ => rfl⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  exact (R.trans J).symm.contractibleSpace

private theorem scaleThreeCoreVertex_earlier {α : Type*} [LinearOrder α]
    {A F : Finset α} (hFA : F ⊆ A) (hF : F.Nonempty) :
    F ∆ A ∈ scaleThreeEarlierFamily A := by
  rw [symmDiff_of_le hFA]
  apply scaleThreeFiltrationKey_lt_of_card_lt
  rw [Finset.card_sdiff_of_subset hFA]
  have hcard := Finset.card_pos.mpr hF
  have hle := Finset.card_le_card hFA
  omega

private def scaleThreeCorePrefixVertex {α : Type*} [LinearOrder α]
    {A F : Finset α} (hFA : F ⊆ A) (hF : F.Nonempty) : scaleThreePrefix A :=
  ⟨F ∆ A, (show scaleThreeFiltrationKey (F ∆ A) < scaleThreeFiltrationKey A from
    scaleThreeCoreVertex_earlier hFA hF).le⟩

private theorem scaleThreeCorePrefixVertex_ne_apex {α : Type*} [LinearOrder α]
    {A F : Finset α} (hFA : F ⊆ A) (hF : F.Nonempty) :
    scaleThreeCorePrefixVertex hFA hF ≠ scaleThreePrefixApex A := by
  intro h
  have he : F ∆ A = A := congrArg Subtype.val h
  have hlt : scaleThreeFiltrationKey (F ∆ A) < scaleThreeFiltrationKey A :=
    scaleThreeCoreVertex_earlier hFA hF
  rw [he] at hlt
  exact (lt_irrefl _) hlt

private def scaleThreePrefixFourCoreLinkVertex {α : Type*} [LinearOrder α]
    {A T : Finset α} (hTA : T ⊆ A) (v : scaleThreeLinkDeletionShell T) :
    LinkVertex (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A) := by
  let G := scaleThreeRipsGraph (scaleThreePrefix A)
  let a := scaleThreePrefixApex A
  change LinkVertex (cliqueComplex G) a
  refine ⟨scaleThreeCorePrefixVertex (v.prop.1.trans hTA) v.prop.2.1,
    (mem_cliqueLinkVertex_iff_adj G a _).mpr ⟨(scaleThreeCorePrefixVertex_ne_apex
      (v.prop.1.trans hTA) v.prop.2.1).symm, ?_⟩⟩
  change (A ∆ (v.val ∆ A)).card ≤ 3
  rw [symmDiff_comm A, symmDiff_symmDiff_cancel_right]
  exact v.prop.2.2

/-- A four-coordinate core in the translated link maps into the actual
link of the full-cube filtration apex. -/
noncomputable def scaleThreePrefixFourCoreLinkMap {α : Type*} [LinearOrder α]
    {A T : Finset α} (hTA : T ⊆ A) :
    C(geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell T)),
      geometricRealization (vertexLink (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A))) := by
  let G := scaleThreeRipsGraph (scaleThreePrefix A)
  let a := scaleThreePrefixApex A
  let f := scaleThreePrefixFourCoreLinkVertex hTA
  refine realizationMap f (fun S hS => ?_)
  have ht := vertexLink_cliqueComplex_eq G a
  apply (Iff.of_eq (congrArg (fun L : AbstractSimplicialComplex (LinkVertex (cliqueComplex G) a) =>
    S.image f ∈ L) ht)).mpr
  apply (mem_cliqueComplex_iff _ _).mpr
  refine ⟨hS.1.image _, ?_⟩
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  have hxy := hS.2 hx hy (fun he => huv (congrArg f he))
  change (f x).val ≠ (f y).val ∧ ((x.val ∆ A) ∆ (y.val ∆ A)).card ≤ 3
  exact ⟨fun he => huv (Subtype.ext he), by simpa only [symmDiff_toggle_pair] using hxy.2⟩

/-- Each coordinate four-core sphere contracts under the attaching map
to the earlier vertex opposite the apex in that four-cube. -/
theorem scaleThreePrefixFourCore_attachment_nullhomotopic {α : Type*} [LinearOrder α] [Fintype α]
    {A T : Finset α} (hTA : T ⊆ A) (hT : T.card = 4) :
    ((vertexLinkInclusion (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A)).comp
      (scaleThreePrefixFourCoreLinkMap hTA)).Nullhomotopic := by
  let K := scaleThreeRipsComplex (scaleThreePrefix A)
  let a := scaleThreePrefixApex A
  have hTn : T.Nonempty := Finset.card_pos.mp (by omega)
  let c : {v : scaleThreePrefix A // v ≠ a} :=
    ⟨scaleThreeCorePrefixVertex hTA hTn, scaleThreeCorePrefixVertex_ne_apex hTA hTn⟩
  let f := (vertexLinkInclusion K a).comp (scaleThreePrefixFourCoreLinkMap hTA)
  refine ⟨realizationVertex _ c, ⟨realizationConeHomotopy _ c f (fun x => ?_)⟩⟩
  have hbase := (f x).prop
  change ((insert c (f x).val.weights.support).image Subtype.val) ∈ K
  rw [Finset.image_insert]
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  rw [Finset.coe_insert, SimpleGraph.isClique_insert]
  refine ⟨hbase.2, fun w hw hn => ⟨hn, ?_⟩⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  have hSupport : (f x).val.weights.support =
      x.val.weights.support.image (fun u : scaleThreeLinkDeletionShell T =>
        (⟨scaleThreeCorePrefixVertex (u.prop.1.trans hTA) u.prop.2.1,
          scaleThreeCorePrefixVertex_ne_apex (u.prop.1.trans hTA) u.prop.2.1⟩ :
          {v : scaleThreePrefix A // v ≠ a})) := by
    change (vertexLinkInclusion K a (scaleThreePrefixFourCoreLinkMap hTA x)).val.weights.support = _
    rw [vertexLinkInclusion_support]
    have hm : (scaleThreePrefixFourCoreLinkMap hTA x).val.weights.support =
        x.val.weights.support.image (scaleThreePrefixFourCoreLinkVertex hTA) := by
      unfold scaleThreePrefixFourCoreLinkMap
      apply realizationMap_support
    rw [hm, Finset.image_image]
    rfl
  rw [hSupport] at hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  change ((T ∆ A) ∆ (u.val ∆ A)).card ≤ 3
  rw [symmDiff_toggle_pair, symmDiff_comm T, symmDiff_of_le u.prop.1,
    Finset.card_sdiff_of_subset u.prop.1, hT]
  have hpos := Finset.card_pos.mpr u.prop.2.1
  omega

private theorem scaleThreeDeletionShell_subset_translatedLink {α : Type*} [LinearOrder α]
    {A B : Finset α} (hBA : B ⊆ A) : scaleThreeLinkDeletionShell B ⊆ scaleThreeTranslatedLink A :=
  fun _ h => Or.inl ⟨h.1.trans hBA, h.2⟩

private def scaleThreeShellMarkedIndices (A : Finset α) : Finset (Σ _ : Finset α, α) :=
  (A.powersetCard 3).sigma (fun T => A.filter fun j => ∀ t ∈ T, j < t)

private abbrev ShellMarkIndex (A : Finset α) := ↥(scaleThreeShellMarkedIndices A)

private theorem scaleThreeShellMarkIndex_spec (i : ShellMarkIndex A) :
    i.val.1 ⊆ A ∧ i.val.1.card = 3 ∧ i.val.2 ∈ A ∧ (∀ t ∈ i.val.1, i.val.2 < t) := by
  obtain ⟨hT, hJ⟩ := Finset.mem_sigma.mp i.prop
  exact ⟨(Finset.mem_powersetCard.mp hT).1, (Finset.mem_powersetCard.mp hT).2,
    (Finset.mem_filter.mp hJ).1, (Finset.mem_filter.mp hJ).2⟩

private def scaleThreeShellMarkCore (i : ShellMarkIndex A) : Finset α :=
  insert i.val.2 i.val.1

private theorem scaleThreeShellMarkCore_card (i : ShellMarkIndex A) : (scaleThreeShellMarkCore i).card = 4 := by
  obtain ⟨_, hT, _, hj⟩ := scaleThreeShellMarkIndex_spec i
  rw [scaleThreeShellMarkCore, Finset.card_insert_of_notMem (fun h => (lt_irrefl _) (hj _ h)), hT]

private theorem scaleThreeShellMarkCore_subset (i : ShellMarkIndex A) : scaleThreeShellMarkCore i ⊆ A := by
  obtain ⟨hT, _, hj, _⟩ := scaleThreeShellMarkIndex_spec i
  exact Finset.insert_subset hj hT

private theorem scaleThreeShellMarkCore_injective :
    Function.Injective (scaleThreeShellMarkCore (A := A)) := by
  intro i j h
  have hi := (scaleThreeShellMarkIndex_spec i).2.2.2
  have hj := (scaleThreeShellMarkIndex_spec j).2.2.2
  have hij : j.val.2 ∈ scaleThreeShellMarkCore i := by
    rw [h]
    exact Finset.mem_insert_self _ _
  have hji : i.val.2 ∈ scaleThreeShellMarkCore j := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  have hp := (Finset.mem_insert.mp hij).elim (fun h' => h'.ge) (fun h' => (hi _ h').le)
  have hq := (Finset.mem_insert.mp hji).elim (fun h' => h'.ge) (fun h' => (hj _ h').le)
  have h' : i.val.2 = j.val.2 := le_antisymm hp hq
  have hT := congrArg (fun S : Finset α => S.erase i.val.2) h
  rw [scaleThreeShellMarkCore, scaleThreeShellMarkCore, Finset.erase_insert (fun h => (lt_irrefl _) (hi _ h)), h',
    Finset.erase_insert (fun h => (lt_irrefl _) (hj _ h))] at hT
  exact Subtype.ext (Sigma.ext hT (heq_of_eq h'))

private theorem scaleThreeShellMarkCore_unique {i k : ShellMarkIndex A}
    (h : ∀ F ∈ scaleThreeShellSevenFacet k.val.1 k.val.2, F ⊆ scaleThreeShellMarkCore i) : k = i := by
  have hT := h k.val.1 (Finset.mem_insert_self _ _)
  have hk := (scaleThreeShellMarkIndex_spec k).2.1
  obtain ⟨V, hV⟩ := scaleThreeShellSixFacet_nonempty k.val.2 hk
  obtain ⟨P, _, _, _, hEq⟩ := mem_scaleThreeShellSixFacet.mp hV
  have hj := h V (Finset.mem_insert_of_mem hV) (hEq.symm ▸ Finset.mem_insert_self _ _)
  apply scaleThreeShellMarkCore_injective
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hj hT)
  change (scaleThreeShellMarkCore i).card ≤ (scaleThreeShellMarkCore k).card
  rw [scaleThreeShellMarkCore_card, scaleThreeShellMarkCore_card]

private def scaleThreeShellMarkedFacet (i : ShellMarkIndex A) : Finset (scaleThreeTranslatedLink A) :=
  Finset.univ.filter (fun v => v.val ∈ scaleThreeShellSevenFacet i.val.1 i.val.2)

private theorem scaleThreeShellMarkedFacet_image (i : ShellMarkIndex A) :
    (scaleThreeShellMarkedFacet i).image Subtype.val = scaleThreeShellSevenFacet i.val.1 i.val.2 := by
  apply Finset.Subset.antisymm
  · intro X hX
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hX
    exact (Finset.mem_filter.mp hv).2
  · intro X hX
    obtain ⟨hTA, hT, hjA, hjT⟩ := scaleThreeShellMarkIndex_spec i
    have hjN : i.val.2 ∉ i.val.1 := fun h => (lt_irrefl _) (hjT _ h)
    have hX' : X ∈ scaleThreeLinkDeletionShell (scaleThreeShellMarkCore i) := by
      rcases Finset.mem_insert.mp hX with rfl | h
      · exact ⟨Finset.subset_insert _ _, Finset.card_pos.mp (by omega), hT.le⟩
      · obtain ⟨P, hP, hp, hn, rfl⟩ := mem_scaleThreeShellSixFacet.mp h
        have hcard := Finset.card_lt_card (hP.ssubset_of_ne hn)
        refine ⟨Finset.insert_subset_insert _ hP, Finset.insert_nonempty _ _, ?_⟩
        rw [Finset.card_insert_of_notMem (fun h => hjN (hP h))]
        omega
    let x : scaleThreeTranslatedLink A :=
      ⟨X, scaleThreeDeletionShell_subset_translatedLink (scaleThreeShellMarkCore_subset i) hX'⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩, rfl⟩

private theorem scaleThreeShellMarkedFacet_card (i : ShellMarkIndex A) :
    (scaleThreeShellMarkedFacet i).card = 7 := by
  obtain ⟨_, hT, _, hj⟩ := scaleThreeShellMarkIndex_spec i
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, scaleThreeShellMarkedFacet_image]
  exact scaleThreeShellSevenFacet_card hT (fun h => (lt_irrefl _) (hj _ h))

private theorem scaleThreeShellMarkedFacet_face (i : ShellMarkIndex A) :
    scaleThreeShellMarkedFacet i ∈ scaleThreeRipsComplex (scaleThreeTranslatedLink A) := by
  obtain ⟨_, hT, _, hj⟩ := scaleThreeShellMarkIndex_spec i
  refine ⟨Finset.card_pos.mp (by rw [scaleThreeShellMarkedFacet_card]; decide), ?_⟩
  intro x hx y hy hxy
  exact ⟨hxy, scaleThreeShellMarker_diameter hT (fun h => (lt_irrefl _) (hj _ h))
    (Finset.mem_insert_of_mem ((Finset.mem_filter.mp hx).2))
    (Finset.mem_insert_of_mem ((Finset.mem_filter.mp hy).2))⟩

private theorem scaleThreeShellMarkedFacet_maximal (i : ShellMarkIndex A)
    {F : Finset (scaleThreeTranslatedLink A)} (hF : F ∈ scaleThreeRipsComplex (scaleThreeTranslatedLink A))
    (hs : scaleThreeShellMarkedFacet i ⊆ F) : F = scaleThreeShellMarkedFacet i := by
  obtain ⟨_, hT, _, hj⟩ := scaleThreeShellMarkIndex_spec i
  apply Finset.image_injective Subtype.val_injective
  rw [scaleThreeShellMarkedFacet_image]
  apply scaleThreeShellSevenFacet_maximal hT (fun h => (lt_irrefl _) (hj _ h))
    (fun _ h => scaleThreeTranslatedLink_vertex_bound h) hF
  rw [← scaleThreeShellMarkedFacet_image i]
  exact Finset.image_subset_image hs

private theorem scaleThreeShellMarkedFacet_iff {F : Finset (scaleThreeTranslatedLink A)} :
    scaleThreeShellTrim A F ↔ ∀ i : ShellMarkIndex A, ¬ scaleThreeShellMarkedFacet i ⊆ F := by
  constructor
  · intro h i hs
    obtain ⟨ht, hc, hj, hjt⟩ := scaleThreeShellMarkIndex_spec i
    apply h i.val.1 (Finset.mem_powersetCard.mpr ⟨ht, hc⟩) i.val.2 hj hjt
    rw [← scaleThreeShellMarkedFacet_image i]
    exact Finset.image_subset_image hs
  · intro h T hT j hj hjT hs
    let i : ShellMarkIndex A := ⟨⟨T, j⟩, Finset.mem_sigma.mpr ⟨hT, Finset.mem_filter.mpr ⟨hj, hjT⟩⟩⟩
    apply h i
    apply (Finset.image_subset_image_iff Subtype.val_injective).mp
    rwa [scaleThreeShellMarkedFacet_image i]

private def scaleThreeTranslatedLinkCoreFaces (B : Finset α) (F : Finset (scaleThreeTranslatedLink A)) : Prop :=
  ∀ v ∈ F, v.val ⊆ B

private noncomputable def scaleThreeTranslatedLinkCoreHomeomorph {B : Finset α} (hBA : B ⊆ A) :
    geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell B)) ≃ₜ
      realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A))
        (scaleThreeTranslatedLinkCoreFaces B) := by
  let G := scaleThreeRipsGraph (scaleThreeTranslatedLink A)
  let O : Set (scaleThreeTranslatedLink A) := {v | v.val ⊆ B}
  let j : scaleThreeLinkDeletionShell B ≃ O :=
    ⟨fun x => ⟨⟨x.val, scaleThreeDeletionShell_subset_translatedLink hBA x.prop⟩, x.prop.1⟩,
      fun x => ⟨x.val.val, x.prop, scaleThreeTranslatedLink_vertex_bound x.val.prop⟩, fun _ => rfl, fun _ => rfl⟩
  let e : scaleThreeRipsGraph (scaleThreeLinkDeletionShell B) ≃g G.induce O := by
    refine ⟨j, ?_⟩
    intro x y
    change ((j x).val ≠ (j y).val ∧ (x.val ∆ y.val).card ≤ 3) ↔
      (x ≠ y ∧ (x.val ∆ y.val).card ≤ 3)
    exact and_congr_left' (not_congr (Subtype.val_injective.eq_iff.trans j.injective.eq_iff))
  have h : Set.range (inducedCliqueRealizationInclusion G O) =
      {x | scaleThreeTranslatedLinkCoreFaces B x.val.weights.support} := by
    ext x
    exact inducedCliqueRealizationInclusion_range_iff G O x
  exact (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso e)).trans
    ((inducedCliqueRealizationRangeHomeomorph G O).trans (Homeomorph.setCongr h))


private theorem scaleThreeTranslatedLinkCoreHomeomorph_support {B : Finset α} (hBA : B ⊆ A)
    (x : geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell B))) :
    (scaleThreeTranslatedLinkCoreHomeomorph hBA x).val.val.weights.support =
      x.val.weights.support.image
        (fun v : scaleThreeLinkDeletionShell B => (⟨v.val, scaleThreeDeletionShell_subset_translatedLink hBA v.prop⟩ :
          scaleThreeTranslatedLink A)) := by
  let O : Set (scaleThreeTranslatedLink A) := {v | v.val ⊆ B}
  let j (v : scaleThreeLinkDeletionShell B) : O :=
    ⟨⟨v.val, scaleThreeDeletionShell_subset_translatedLink hBA v.prop⟩, v.prop.1⟩
  change ((x.val.map j).map (Subtype.val : O → scaleThreeTranslatedLink A)).weights.support = _
  rw [← StdSimplex.map_comp, StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.nonneg]
  rfl

private theorem scaleThreeShellMarkedFacet_core (i : ShellMarkIndex A) :
    scaleThreeTranslatedLinkCoreFaces (scaleThreeShellMarkCore i) (scaleThreeShellMarkedFacet i) := by
  intro v hv
  have h := Finset.mem_image_of_mem Subtype.val hv
  rw [scaleThreeShellMarkedFacet_image] at h
  exact scaleThreeShellSevenFacet_inside (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) h

private theorem scaleThreeShellMarkedFacet_core_unique {i k : ShellMarkIndex A}
    {F : Finset (scaleThreeTranslatedLink A)}
    (hF : scaleThreeTranslatedLinkCoreFaces (scaleThreeShellMarkCore i) F)
    (hk : scaleThreeShellMarkedFacet k ⊆ F) : k = i := by
  apply scaleThreeShellMarkCore_unique
  intro V hV
  rw [← scaleThreeShellMarkedFacet_image k] at hV
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hV
  exact hF v (hk hv)

private theorem scaleThreeShellMarkedFacet_injective :
    Function.Injective (scaleThreeShellMarkedFacet (A := A)) := by
  intro i k he
  exact scaleThreeShellMarkedFacet_core_unique (scaleThreeShellMarkedFacet_core k) he.le

private theorem scaleThreeTranslatedLinkCore_trim_contractible (i : ShellMarkIndex A) :
    ContractibleSpace (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A))
      (fun F => (¬ scaleThreeShellMarkedFacet i ⊆ F) ∧
        scaleThreeTranslatedLinkCoreFaces (scaleThreeShellMarkCore i) F)) := by
  let B := scaleThreeShellMarkCore i
  let V := Fin 7 × Bool
  let K := scaleThreeRipsComplex (scaleThreeTranslatedLink A)
  let L := cliqueComplex (crossPolytopeGraph 6)
  let O := scaleThreeTranslatedLinkCoreFaces (A := A) B
  let hB : B ⊆ A := scaleThreeShellMarkCore_subset i
  let g := scaleThreeFourCoreGraphIso B (scaleThreeShellMarkCore_card i)
  let xEq : geometricRealization L ≃ₜ geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell B)) :=
    realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso g)
  let e := xEq.trans (scaleThreeTranslatedLinkCoreHomeomorph hB)
  let v (p : V) : scaleThreeTranslatedLink A :=
    ⟨(g p).val, scaleThreeDeletionShell_subset_translatedLink hB (g p).prop⟩
  have hv : Function.Injective v := fun p q h => by
    have h' : (v p).val = (v q).val := congrArg Subtype.val h
    exact g.injective (Subtype.ext h')
  have hsupp (x : geometricRealization L) : (e x).val.val.weights.support = x.val.weights.support.image v := by
    let w : V → scaleThreeLinkDeletionShell B := g.toEquiv
    let f (z : scaleThreeLinkDeletionShell B) : scaleThreeTranslatedLink A :=
      ⟨z.val, scaleThreeDeletionShell_subset_translatedLink hB z.prop⟩
    change (scaleThreeTranslatedLinkCoreHomeomorph hB (xEq x)).val.val.weights.support = _
    rw [scaleThreeTranslatedLinkCoreHomeomorph_support]
    change (StdSimplex.map w x.val).weights.support.image f = _
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.nonneg, Finset.image_image]
    rfl
  let M := scaleThreeShellMarkedFacet i
  let F : Finset V := Finset.univ.filter (fun p => v p ∈ M)
  have he : F.image v = M := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    · intro hx
      have hxB := scaleThreeShellMarkedFacet_core i x hx
      let x' : scaleThreeLinkDeletionShell B :=
        ⟨x.val, hxB, scaleThreeTranslatedLink_vertex_bound x.prop⟩
      obtain ⟨p, hp⟩ := g.surjective x'
      have h' : (g p).val = x'.val := congrArg Subtype.val hp
      have hpx : v p = x := Subtype.ext h'
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx.symm ▸ hx⟩, hpx⟩
  have hF : F ∈ L := by
    have hMF := scaleThreeShellMarkedFacet_face i
    have hne : (F.image v).Nonempty := by
      rw [he]
      exact hMF.1
    refine ⟨Finset.image_nonempty.mp hne, ?_⟩
    intro x hx y hy hxy
    have hxM : v x ∈ M := (Finset.mem_filter.mp hx).2
    have hyM : v y ∈ M := (Finset.mem_filter.mp hy).2
    exact (g.map_adj_iff).mp ⟨fun h => hxy (g.injective h), (hMF.2 hxM hyM (fun he => hxy (hv he))).2⟩
  have hcard : F.card = 7 := by
    rw [← Finset.card_image_of_injective _ hv, he, scaleThreeShellMarkedFacet_card]
  let e' := e.subtype (p := fun x => ¬ F ⊆ x.val.weights.support)
    (q := fun x => ¬ M ⊆ x.val.val.weights.support) (fun x => by
      rw [hsupp, ← he, Finset.image_subset_image_iff hv])
  let pack : {x : realizationOnFaces K O // ¬ M ⊆ x.val.val.weights.support} ≃ₜ
      realizationOnFaces K (fun F => (¬ M ⊆ F) ∧ O F) :=
    ⟨⟨fun x => ⟨x.val.val, x.prop, x.val.prop⟩, fun x => ⟨⟨x.val, x.prop.2⟩, x.prop.1⟩,
      fun _ => rfl, fun _ => rfl⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let := crossPolytope_withoutFacet_contractible 6 hF hcard
  exact (e'.trans pack).symm.contractibleSpace

omit [Fintype α] in
private theorem scaleThreeShellInclusion_faces_iff {D E : Set (Finset α)} (h : E ⊆ D)
    (F : Finset E) : F.image (scaleThreeVertexInclusion h) ∈ scaleThreeRipsComplex D ↔
      F ∈ scaleThreeRipsComplex E := by
  let e := scaleThreeVertexInclusion h
  refine ⟨fun hF => ⟨Finset.image_nonempty.mp hF.1, ?_⟩, scaleThreeVertexInclusion_faces h F⟩
  intro u hu v hv huv
  exact ⟨huv, (hF.2 (Finset.mem_image_of_mem e hu) (Finset.mem_image_of_mem e hv)
    (fun he => huv (e.injective he))).2⟩

private abbrev shellVertexInLink (A : Finset α) :=
  scaleThreeVertexInclusion (scaleThreeDeletionShell_subset_translatedLink (A := A) Finset.Subset.rfl)

private theorem scaleThreeShellMarkedFacet_in_range (i : ShellMarkIndex A) :
    (scaleThreeShellMarkedFacet i : Set (scaleThreeTranslatedLink A)) ⊆ Set.range (shellVertexInLink A) := by
  intro v hv
  exact ⟨⟨v.val, (scaleThreeShellMarkedFacet_core i v hv).trans (scaleThreeShellMarkCore_subset i),
    scaleThreeTranslatedLink_vertex_bound v.prop⟩, rfl⟩

private def deletionShellFacet (i : ShellMarkIndex A) : Finset (scaleThreeLinkDeletionShell A) :=
  Finset.univ.filter (fun v => shellVertexInLink A v ∈ scaleThreeShellMarkedFacet i)

private theorem deletionShellFacet_image (i : ShellMarkIndex A) :
    (deletionShellFacet i).image (shellVertexInLink A) = scaleThreeShellMarkedFacet i := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hu).2
  · intro hv
    obtain ⟨u, rfl⟩ := scaleThreeShellMarkedFacet_in_range i hv
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

private theorem deletionShellFacet_card (i : ShellMarkIndex A) : (deletionShellFacet i).card = 7 := by
  rw [← Finset.card_image_of_injective _ (shellVertexInLink A).injective, deletionShellFacet_image,
    scaleThreeShellMarkedFacet_card]

private theorem deletionShellFacet_face (i : ShellMarkIndex A) :
    deletionShellFacet i ∈ scaleThreeRipsComplex (scaleThreeLinkDeletionShell A) := by
  apply (scaleThreeShellInclusion_faces_iff _ _).mp
  rw [deletionShellFacet_image]
  exact scaleThreeShellMarkedFacet_face i

private theorem deletionShellFacet_maximal (i : ShellMarkIndex A)
    {F : Finset (scaleThreeLinkDeletionShell A)} (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
    (h : deletionShellFacet i ⊆ F) : F = deletionShellFacet i := by
  apply Finset.image_injective (shellVertexInLink A).injective
  rw [deletionShellFacet_image]
  apply scaleThreeShellMarkedFacet_maximal i ((scaleThreeShellInclusion_faces_iff _ _).mpr hF)
  rw [← deletionShellFacet_image i]
  exact Finset.image_subset_image h

private theorem deletionShellFacet_injective :
    Function.Injective (deletionShellFacet (A := A)) := by
  intro i j h
  apply scaleThreeShellMarkedFacet_injective
  rw [← deletionShellFacet_image i, ← deletionShellFacet_image j, h]

private theorem scaleThreeShellTrim_iff_deletionShellFacet {F : Finset (scaleThreeLinkDeletionShell A)} :
    scaleThreeShellTrim A F ↔ ∀ i : ShellMarkIndex A, ¬ deletionShellFacet i ⊆ F := by
  have h : scaleThreeShellTrim A (F.image (shellVertexInLink A)) ↔ scaleThreeShellTrim A F := by
    unfold scaleThreeShellTrim
    rw [Finset.image_image]
    rfl
  rw [← h, scaleThreeShellMarkedFacet_iff]
  apply forall_congr'
  intro i
  rw [← deletionShellFacet_image i, Finset.image_subset_image_iff (shellVertexInLink A).injective]

/-- The deletion shell with the marked six-simplex interiors removed. -/
abbrev ScaleThreeTrimmedDeletionShell (A : Finset α) :=
  realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)) (scaleThreeShellTrim A)

/-- The trimmed shell is the realization of the face-restricted finite complex. -/
def scaleThreeTrimmedDeletionShell_homeomorph (A : Finset α) :
    geometricRealization (scaleThreeShellTrimComplex A (scaleThreeLinkDeletionShell A)) ≃ₜ
      ScaleThreeTrimmedDeletionShell A :=
  faceRestrictedComplexRealizationHomeomorph _ _ _ _

omit [Fintype α] in
/-- The face predicate of the trimmed deletion shell is hereditary. -/
theorem scaleThreeTrimmedDeletionShell_lower (A : Finset α)
    {F T : Finset (scaleThreeLinkDeletionShell A)} (hF : scaleThreeShellTrim A F)
    (hT : T ⊆ F) : scaleThreeShellTrim A T :=
  scaleThreeShellTrim_mono hF hT

private theorem trimmedDeletionShell_pathConnected (A : Finset α) (hA : A.Nonempty) :
    PathConnectedSpace (ScaleThreeTrimmedDeletionShell A) := by
  let K := scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)
  let v (u : scaleThreeLinkDeletionShell A) : ScaleThreeTrimmedDeletionShell A :=
    ⟨realizationVertex K u, scaleThreeShellTrim_small (by
      change (Finsupp.single u (1 : ℝ)).support.card < 7
      simp)⟩
  have hs (u : scaleThreeLinkDeletionShell A) : (v u).val.val.weights.support = {u} := by
    change (Finsupp.single u (1 : ℝ)).support = _
    simp
  have hj {x y : ScaleThreeTrimmedDeletionShell A}
      (hK : x.val.val.weights.support ∪ y.val.val.weights.support ∈ K)
      (hP : scaleThreeShellTrim A (x.val.val.weights.support ∪ y.val.val.weights.support)) : Joined x y :=
    realizationOnFaces_joined_of_support_union K _ (fun {_ _} hp hsub => scaleThreeShellTrim_mono hp hsub) hK hP
  have edge (u w : scaleThreeLinkDeletionShell A) (h : (u.val ∆ w.val).card ≤ 3) : Joined (v u) (v w) := by
    apply hj
    · rw [hs, hs, Finset.singleton_union]
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun hn => ⟨hn, h⟩
    · rw [hs, hs, Finset.singleton_union]
      exact scaleThreeShellTrim_small ((Finset.card_insert_le _ _).trans_lt (by simp))
  let s (a : α) (ha : a ∈ A) : scaleThreeLinkDeletionShell A :=
    ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty _, by simp⟩
  obtain ⟨a, ha⟩ := hA
  have reach (u : scaleThreeLinkDeletionShell A) : Joined (v (s a ha)) (v u) := by
    obtain ⟨b, hb⟩ := u.prop.2.1
    let w := s b (u.prop.1 hb)
    apply (edge (s a ha) w ?_).trans (edge w u ?_)
    · exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
        ((Finset.card_union_le _ _).trans (by change ({a} : Finset α).card + ({b} : Finset α).card ≤ 3; simp))
    · rw [show w.val ∆ u.val = u.val \ w.val from symmDiff_of_le (Finset.singleton_subset_iff.mpr hb)]
      exact (Finset.card_le_card Finset.sdiff_subset).trans u.prop.2.2
  have all (x : ScaleThreeTrimmedDeletionShell A) : Joined (v (s a ha)) x := by
    obtain ⟨u, hu⟩ := x.val.val.support_weights_nonempty
    apply (reach u).trans
    apply hj
    · rw [hs, Finset.singleton_union, Finset.insert_eq_of_mem hu]
      exact x.val.prop
    · rw [hs, Finset.singleton_union, Finset.insert_eq_of_mem hu]
      exact x.prop
  exact ⟨⟨v (s a ha)⟩, fun x y => (all x).symm.trans (all y)⟩

private def deletionShellFacetEmbedding (i : ShellMarkIndex A) : Fin 7 ↪ scaleThreeLinkDeletionShell A :=
  ((deletionShellFacet i).equivFinOfCardEq (deletionShellFacet_card i)).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

private theorem deletionShellFacetEmbedding_univ (i : ShellMarkIndex A) :
    Finset.univ.map (deletionShellFacetEmbedding i) = deletionShellFacet i := by
  let e := (deletionShellFacet i).equivFinOfCardEq (deletionShellFacet_card i)
  ext u
  constructor
  · intro hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hu
    exact (e.symm k).prop
  · intro hu
    exact Finset.mem_map.mpr ⟨e ⟨u, hu⟩, Finset.mem_univ _, congrArg Subtype.val (e.symm_apply_apply _)⟩

private theorem deletionShellFacetEmbedding_face (i : ShellMarkIndex A) :
    Finset.univ.map (deletionShellFacetEmbedding i) ∈ scaleThreeRipsComplex (scaleThreeLinkDeletionShell A) :=
  (deletionShellFacetEmbedding_univ i).symm ▸ deletionShellFacet_face i

private theorem deletionShellFacetEmbedding_boundary (i : ShellMarkIndex A)
    (F : Finset (scaleThreeLinkDeletionShell A)) (h : F ⊂ Finset.univ.map (deletionShellFacetEmbedding i)) :
    scaleThreeShellTrim A F := by
  apply scaleThreeShellTrim_small
  have hc := Finset.card_lt_card h
  rwa [deletionShellFacetEmbedding_univ, deletionShellFacet_card] at hc

private theorem deletionShellFacet_boundary_nullhomotopic (i : ShellMarkIndex A) :
    (realizationFacetBoundaryInclusion (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
      (scaleThreeShellTrim A) (d := 5) (deletionShellFacetEmbedding i) (deletionShellFacetEmbedding_face i)
      (fun F h _ => deletionShellFacetEmbedding_boundary i F h)).Nullhomotopic := by
  let B := scaleThreeShellMarkCore i
  let K := scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)
  let U := deletionShellFacet i
  let hBA : scaleThreeLinkDeletionShell B ⊆ scaleThreeLinkDeletionShell A :=
    fun _ h => ⟨h.1.trans (scaleThreeShellMarkCore_subset i), h.2⟩
  let g : crossPolytopeGraph 6 ≃g scaleThreeRipsGraph (scaleThreeLinkDeletionShell B) :=
    scaleThreeFourCoreGraphIso B (scaleThreeShellMarkCore_card i)
  let e := g.toEquiv.toEmbedding.trans (scaleThreeVertexInclusion hBA)
  have he (v : scaleThreeLinkDeletionShell A) : v ∈ Set.range e ↔ v.val ⊆ B := by
    constructor
    · rintro ⟨p, rfl⟩
      exact (g p).prop.1
    · intro hv
      obtain ⟨p, hp⟩ := g.surjective ⟨v.val, hv, v.prop.2⟩
      exact ⟨p, Subtype.ext (congrArg (fun w : scaleThreeLinkDeletionShell B => w.val) hp)⟩
  have hf (F : Finset (Fin 7 × Bool)) :
      F.image e ∈ K ↔ F ∈ cliqueComplex (crossPolytopeGraph 6) := by
    change F.image ((scaleThreeVertexInclusion hBA) ∘ (g : (Fin 7 × Bool) → scaleThreeLinkDeletionShell B)) ∈ K ↔ _
    rw [← Finset.image_image]
    change (F.image g).image (scaleThreeVertexInclusion hBA) ∈ scaleThreeRipsComplex _ ↔ _
    rw [scaleThreeShellInclusion_faces_iff]
    change F.image (cliqueComplexIsoOfGraphIso g).toEquiv.toEmbedding ∈
      cliqueComplex (scaleThreeRipsGraph (scaleThreeLinkDeletionShell B)) ↔ _
    rw [← Finset.map_eq_image]
    exact (cliqueComplexIsoOfGraphIso g).map_face_iff F
  have hU : (U : Set _) ⊆ Set.range e :=
    fun v hv => (he v).mpr (scaleThreeShellMarkedFacet_core i _
      ((Finset.mem_filter.mp hv).2))
  let Q (F : Finset (scaleThreeLinkDeletionShell A)) := (F : Set _) ⊆ Set.range e ∧ ¬ U ⊆ F
  have hTrim (F : Finset (scaleThreeLinkDeletionShell A)) (hF : Q F) : scaleThreeShellTrim A F := by
    apply scaleThreeShellTrim_iff_deletionShellFacet.mpr
    intro j hj
    have hij := scaleThreeShellMarkedFacet_core_unique (i := i) (k := j)
      (F := F.image (shellVertexInLink A)) (by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact (he u).mp (hF.1 hu))
      (by rw [← deletionShellFacet_image]; exact Finset.image_subset_image hj)
    subst j
    exact hF.2 hj
  let f := realizationFacetBoundaryInclusion K (scaleThreeShellTrim A) (d := 5)
    (deletionShellFacetEmbedding i) (deletionShellFacetEmbedding_face i)
    (fun F h _ => deletionShellFacetEmbedding_boundary i F h)
  have hQ (x : simplexCoordinateBoundary 6) : Q (f x).val.val.weights.support := by
    have hS : (f x).val.val.weights.support ⊂ U := by
      change (realizationFacetInclusion K (deletionShellFacetEmbedding i)
        (deletionShellFacetEmbedding_face i) x.val).val.weights.support ⊂ deletionShellFacet i
      rw [realizationFacetInclusion_support, ← deletionShellFacetEmbedding_univ i, Finset.map_ssubset_map]
      exact (simplexCoordinateBoundary_support_iff _).mp x.prop
    exact ⟨fun _ h => hU (hS.le h), hS.not_ge⟩
  let fQ : C(simplexCoordinateBoundary 6, realizationOnFaces K Q) :=
    ⟨fun x => ⟨(f x).val, hQ x⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let inc : C(realizationOnFaces K Q, ScaleThreeTrimmedDeletionShell A) :=
    ⟨fun x => ⟨x.val, hTrim _ x.prop⟩, continuous_subtype_val.subtype_mk _⟩
  let ball : realizationOnFaces K Q ≃ₜ EuclideanClosedBall 6 :=
    realizationOnFaces_crossPolytope_withoutFacet_homeomorphClosedBall
      K 6 e hf (deletionShellFacet_face i) (deletionShellFacet_card i) hU
  let : ContractibleSpace (EuclideanClosedBall 6) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have hNull := (contractible_iff_id_nullhomotopic (realizationOnFaces K Q)).mp ball.contractibleSpace
  exact (hNull.comp_left fQ).comp_right inc

set_option maxHeartbeats 600000 in
/-- Reattaching the marked six-simplices to the trimmed shell wedges on one
six-sphere for each four-subset. The attaching maps factor through closed balls. -/
theorem scaleThreeLinkDeletionShell_trim_reattach (A : Finset α) (hA : A.Nonempty) :
    ∃ p : ScaleThreeTrimmedDeletionShell A,
      Nonempty (geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)) ≃ₕ
        PointedWedge p (sphereBouquetBasepoint 6 (A.card.choose 4))) := by
  let K := scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)
  let P (F : Finset (scaleThreeLinkDeletionShell A)) := scaleThreeShellTrim A F
  let I := ShellMarkIndex A
  let : PathConnectedSpace (ScaleThreeTrimmedDeletionShell A) := trimmedDeletionShell_pathConnected A hA
  obtain ⟨p⟩ := (inferInstance : Nonempty (ScaleThreeTrimmedDeletionShell A))
  obtain ⟨e⟩ := realizationFacetFamilyAttachmentSplit K P
    (fun {_ _} _ hp ht _ => scaleThreeShellTrim_mono hp ht) p 5 (Finset.univ : Finset I)
    deletionShellFacetEmbedding deletionShellFacetEmbedding_face
    (fun i F h _ => deletionShellFacetEmbedding_boundary i F h)
    (fun i _ h => scaleThreeShellTrim_iff_deletionShellFacet.mp h i (deletionShellFacetEmbedding_univ i).symm.le)
    (fun i _ j _ h => deletionShellFacet_injective
      ((deletionShellFacetEmbedding_univ i).symm.trans (h.trans (deletionShellFacetEmbedding_univ j))))
    (fun i _ => deletionShellFacet_boundary_nullhomotopic i)
  have hAll (x : geometricRealization K) : P x.val.weights.support ∨
      ∃ i ∈ (Finset.univ : Finset I), x.val.weights.support ⊆ Finset.univ.map (deletionShellFacetEmbedding i) := by
    by_cases h : P x.val.weights.support
    · exact Or.inl h
    · have h' : ∃ i : I, deletionShellFacet i ⊆ x.val.weights.support := by
        simpa only [P, scaleThreeShellTrim_iff_deletionShellFacet, not_forall, not_not] using h
      obtain ⟨i, hi⟩ := h'
      exact Or.inr ⟨i, Finset.mem_univ _, (deletionShellFacet_maximal i x.prop hi).le.trans
        (deletionShellFacetEmbedding_univ i).symm.le⟩
  let u : geometricRealization K ≃ₜ realizationOnFaces K
      (fun F => P F ∨ ∃ i ∈ (Finset.univ : Finset I), F ⊆ Finset.univ.map (deletionShellFacetEmbedding i)) :=
    ⟨⟨fun x => ⟨x, hAll x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
      continuous_id.subtype_mk _, continuous_subtype_val⟩
  have hc : (Finset.univ : Finset I).card = A.card.choose 4 := by
    rw [Finset.card_univ, Fintype.card_coe, scaleThreeShellMarkedIndices, Finset.card_sigma]
    exact scaleThreeShellTripleSphereCount_sum A
  rw [hc] at e
  exact ⟨p, ⟨u.toHomotopyEquiv.trans e⟩⟩


private def scaleThreeTranslatedLinkAttachment (A : Finset α) :
    C(geometricRealization (scaleThreeRipsComplex (scaleThreeTranslatedLink A)),
      geometricRealization (vertexDeletion (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A))) :=
  (vertexLinkInclusion _ _).comp (realizationHomotopyEquivOfIso (scaleThreePrefixLinkIso A)).invFun

private theorem scaleThreeTranslatedLinkAttachment_core_null {B : Finset α} (hBA : B ⊆ A) (hB : B.card = 4) :
    ((scaleThreeTranslatedLinkAttachment A).comp
      (ContinuousMap.subtypeVal {x | scaleThreeTranslatedLinkCoreFaces B x.val.weights.support})).Nullhomotopic := by
  let e := scaleThreeTranslatedLinkCoreHomeomorph hBA
  let u := (scaleThreeTranslatedLinkAttachment A).comp
    (ContinuousMap.subtypeVal {x | scaleThreeTranslatedLinkCoreFaces B x.val.weights.support})
  let j := realizationHomeomorphOfIso (scaleThreePrefixLinkIso A)
  have he (x : geometricRealization (scaleThreeRipsComplex (scaleThreeLinkDeletionShell B))) :
      (e x).val = j (scaleThreePrefixFourCoreLinkMap hBA x) := by
    apply Subtype.ext
    let V := scaleThreeLinkDeletionShell B
    let D := scaleThreeTranslatedLink A
    let O : Set D := {v | v.val ⊆ B}
    let q (v : V) : O := ⟨⟨v.val, scaleThreeDeletionShell_subset_translatedLink hBA v.prop⟩, v.prop.1⟩
    change (x.val.map q).map (Subtype.val : O → D) =
      (x.val.map (scaleThreePrefixFourCoreLinkVertex hBA)).map (scaleThreePrefixLinkIso A).toEquiv
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    congr 1
    funext v
    apply Subtype.ext
    change v.val = (v.val ∆ A) ∆ A
    exact (symmDiff_symmDiff_cancel_right _ _).symm
  have hc : u.comp e.toHomotopyEquiv.toFun = (vertexLinkInclusion _ _).comp
      (scaleThreePrefixFourCoreLinkMap hBA) := by
    apply ContinuousMap.ext
    intro x
    change (vertexLinkInclusion _ _) (j.symm (e x).val) =
      (vertexLinkInclusion _ _) (scaleThreePrefixFourCoreLinkMap hBA x)
    rw [he, Homeomorph.symm_apply_apply]
  have h := (scaleThreePrefixFourCore_attachment_nullhomotopic hBA hB)
  rw [← hc] at h
  have hEq : (u.comp e.toHomotopyEquiv.toFun).comp e.symm.toHomotopyEquiv.toFun = u := by
    apply ContinuousMap.ext
    intro x
    exact congrArg u (e.apply_symm_apply x)
  change u.Nullhomotopic
  rw [← hEq]
  exact h.comp_left _


set_option maxHeartbeats 850000 in
private theorem scaleThreeTranslatedLinkAttachment_null {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty)
    {a b : ℕ}
    (eOld : geometricRealization (scaleThreeRipsComplex (scaleThreeEarlierFamily A)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 7 a) (sphereBouquetBasepoint 4 b)) :
    (scaleThreeTranslatedLinkAttachment A).Nullhomotopic := by
  let D := scaleThreeTranslatedLink A
  let K := scaleThreeRipsComplex D
  let g := scaleThreeTranslatedLinkAttachment A
  let I := ShellMarkIndex A
  let M := scaleThreeShellMarkedFacet (A := A)
  let P (R : Finset I) (F : Finset D) := scaleThreeShellTrim A F ∨ ∃ i ∈ R, F ⊆ M i
  let map (R : Finset I) := g.comp (ContinuousMap.subtypeVal {x | P R x.val.weights.support})
  have h (R : Finset I) : (map R).Nullhomotopic := by
    induction R using Finset.induction_on with
    | empty =>
      obtain ⟨e⟩ := scaleThreeTranslatedLink_trim_bouquet A hA
      let f := g.comp (ContinuousMap.subtypeVal {x | scaleThreeShellTrim A x.val.weights.support})
      have hf : f.Nullhomotopic := nullhomotopic_of_models e
        ((realizationHomotopyEquivOfIso (scaleThreePrefixDeletionIso A)).trans eOld)
        (sphereBouquet_to_mixedWedge_nullhomotopic (by decide : 3 < 7) (by decide : 3 < 4) _ a b) f
      let r : C(realizationOnFaces K (P ∅), realizationOnFaces K (scaleThreeShellTrim A)) :=
        ⟨fun x => ⟨x.val, x.prop.resolve_right (fun ⟨i, hi, _⟩ => Finset.notMem_empty i hi)⟩,
          continuous_subtype_val.subtype_mk _⟩
      exact hf.comp_left r
    | @insert i R hi ih =>
      let C (F : Finset D) := scaleThreeTranslatedLinkCoreFaces (scaleThreeShellMarkCore i) F
      have hCard := scaleThreeShellMarkedFacet_card i
      let e : Fin 7 ↪ D :=
        ((M i).equivFinOfCardEq hCard).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
      have he : (Finset.univ : Finset (Fin 7)).map e = M i := by
        ext v
        constructor
        · intro hv
          obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hv
          exact (((M i).equivFinOfCardEq hCard).symm k).prop
        · intro hv
          exact Finset.mem_map.mpr ⟨(M i).equivFinOfCardEq hCard ⟨v, hv⟩, Finset.mem_univ _,
            congrArg Subtype.val (((M i).equivFinOfCardEq hCard).symm_apply_apply ⟨v, hv⟩)⟩
      have hP : ∀ ⦃F T⦄, F ∈ K → P R F → T ⊆ F → T.Nonempty → P R T :=
        fun {_ _} _ hp ht _ => hp.imp (fun hb => scaleThreeShellTrim_mono hb ht)
          (fun ⟨j, hj, hjF⟩ => ⟨j, hj, ht.trans hjF⟩)
      have hC : ∀ ⦃F T⦄, F ∈ K → C F → T ⊆ F → T.Nonempty → C T :=
        fun {_ _} _ h ht _ v hv => h v (ht hv)
      have hNo (F : Finset D) (hF : P R F) : ¬ M i ⊆ F := by
        intro hsub
        rcases hF with hp | ⟨j, hj, hsub'⟩
        · exact scaleThreeShellMarkedFacet_iff.mp hp i hsub
        · have hEq := scaleThreeShellMarkedFacet_maximal i (scaleThreeShellMarkedFacet_face j)
            (hsub.trans hsub')
          exact hi (scaleThreeShellMarkedFacet_injective hEq.symm ▸ hj)
      have hInter (F : Finset D) :
          P R F ∧ C F ↔ (¬ M i ⊆ F) ∧ C F := by
        constructor
        · rintro ⟨hP', hC'⟩
          exact ⟨hNo F hP', hC'⟩
        · rintro ⟨hN, hC'⟩
          refine ⟨Or.inl (scaleThreeShellMarkedFacet_iff.mpr (fun k hk => ?_)), hC'⟩
          have he := scaleThreeShellMarkedFacet_core_unique hC' hk
          exact hN (he ▸ hk)
      have hContract : ContractibleSpace (realizationOnFaces K (fun F => P R F ∧ C F)) := by
        have hEq : {x : geometricRealization K | P R x.val.weights.support ∧ C x.val.weights.support} =
            {x : geometricRealization K | (¬ M i ⊆ x.val.weights.support) ∧ C x.val.weights.support} := by
          ext x
          exact hInter x.val.weights.support
        let := scaleThreeTranslatedLinkCore_trim_contractible i
        exact (Homeomorph.setCongr hEq).contractibleSpace
      let U := (Finset.univ : Finset (Fin 7)).map e
      let f := g.comp (ContinuousMap.subtypeVal {x : geometricRealization K | P R x.val.weights.support ∨
        x.val.weights.support ⊆ U})
      have hCov {F : Finset D} (hF : F ∈ K) (hCF : C F) : P R F ∨ F ⊆ U := by
        by_cases hSub : M i ⊆ F
        · exact Or.inr ((scaleThreeShellMarkedFacet_maximal i hF hSub).trans he.symm).le
        · exact Or.inl ((hInter F).mpr ⟨hSub, hCF⟩).1
      have hf := realizationFacetAttachment_nullhomotopic K (P R) C hP hC (d := 5) e
        (he.symm ▸ scaleThreeShellMarkedFacet_face i) (he.symm ▸ scaleThreeShellMarkedFacet_core i)
        (fun T hT _ => Or.inl (scaleThreeShellTrim_small
          (by have hc := Finset.card_lt_card hT; rwa [he, hCard] at hc)))
        (he.symm ▸ fun h => hNo (M i) h Finset.Subset.rfl) (fun {_} => hCov) hContract f ih
        (scaleThreeTranslatedLinkAttachment_core_null (scaleThreeShellMarkCore_subset i)
          (scaleThreeShellMarkCore_card i))
      have hInto (x : realizationOnFaces K (P (insert i R))) :
          P R x.val.val.weights.support ∨ x.val.val.weights.support ⊆ U := by
        rcases x.prop with hp | ⟨j, hj, h⟩
        · exact Or.inl (Or.inl hp)
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · apply Or.inr
            change _ ⊆ (Finset.univ : Finset (Fin 7)).map e
            rwa [he]
          · exact Or.inl (Or.inr ⟨j, hj, h⟩)
      let r : C(realizationOnFaces K (P (insert i R)), realizationOnFaces K (fun F => P R F ∨ F ⊆ U)) :=
        ⟨fun x => ⟨x.val, hInto x⟩, continuous_subtype_val.subtype_mk hInto⟩
      exact hf.comp_left r
  have hAll (x : geometricRealization K) : P Finset.univ x.val.weights.support := by
    by_cases hp : scaleThreeShellTrim A x.val.weights.support
    · exact Or.inl hp
    · have hn : ¬ ∀ i : I, ¬ M i ⊆ x.val.weights.support :=
        fun h => hp (scaleThreeShellMarkedFacet_iff.mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      exact Or.inr ⟨i, Finset.mem_univ _, (scaleThreeShellMarkedFacet_maximal i x.prop (not_not.mp hi)).le⟩
  let r : C(geometricRealization K, realizationOnFaces K (P Finset.univ)) :=
    ⟨fun x => ⟨x, hAll x⟩, continuous_id.subtype_mk hAll⟩
  exact (h Finset.univ).comp_left r

/-- Each attaching map in the full-cube filtration is nullhomotopic when
the preceding realization is the stated mixed sphere bouquet. -/
theorem scaleThreePrefix_attachment_nullhomotopic {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty)
    {a b : ℕ}
    (eOld : geometricRealization (scaleThreeRipsComplex (scaleThreeEarlierFamily A)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 7 a) (sphereBouquetBasepoint 4 b)) :
    (vertexLinkInclusion (scaleThreeRipsComplex (scaleThreePrefix A)) (scaleThreePrefixApex A)).Nullhomotopic := by
  have h := scaleThreeTranslatedLinkAttachment_null A hA eOld
  let e := realizationHomeomorphOfIso (scaleThreePrefixLinkIso A)
  have he : (scaleThreeTranslatedLinkAttachment A).comp e.toHomotopyEquiv.toFun = vertexLinkInclusion _ _ := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (vertexLinkInclusion _ _) (e.symm_apply_apply x)
  rw [← he]
  exact h.comp_left _

/-- The actual full-cube scale-three realization is a wedge of the counted
four- and seven-sphere bouquets in every dimension. -/
theorem scaleThreeFullCube_mixedWedge {n : ℕ} :
    Nonempty (geometricRealization (scaleThreeRipsComplex (Set.univ : Set (Finset (Fin n)))) ≃ₕ
      PointedWedge
        (sphereBouquetBasepoint 4 (∑ A : Finset (Fin n), scaleThreeTranslatedLinkSphereCount A))
        (sphereBouquetBasepoint 7 (∑ A : Finset (Fin n), A.card.choose 4))) :=
  scaleThreeFullCube_mixedWedge_of_null (fun A _ _ hA e =>
    scaleThreePrefix_attachment_nullhomotopic A (Finset.card_pos.mp (by omega)) e)


/-- For a flag downset, inserting a vertex into an existing face requires
its singleton and every pair it forms with the old face. -/
theorem flagDownset_insert_mem_iff {α : Type*} [DecidableEq α] {D : Set (Finset α)}
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2) {F : Finset α} (hF : F ∈ D)
    (j : α) : insert j F ∈ D ↔ ({j} : Finset α) ∈ D ∧ ∀ t ∈ F, ({j, t} : Finset α) ∈ D := by
  constructor
  · intro h
    exact ⟨hD h (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)),
      fun t ht => hD h (Finset.insert_subset (Finset.mem_insert_self _ _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ht)))⟩
  · rintro ⟨hj, hp⟩
    by_contra hn
    obtain ⟨S, hsub, hS⟩ := exists_minimalNonface_subset D (insert j F) hn
    apply hS.1
    by_cases hjS : j ∈ S
    · have hsmall := hflag S hS
      have hcap : (S.erase j).card ≤ 1 := by rw [Finset.card_erase_of_mem hjS]; omega
      have hsub' : S.erase j ⊆ F := by
        intro t ht
        obtain ⟨hnj, htS⟩ := Finset.mem_erase.mp ht
        exact (Finset.mem_insert.mp (hsub htS)).resolve_left hnj
      rcases (S.erase j).eq_empty_or_nonempty with h0 | hN
      · have he := Finset.insert_erase hjS
        rw [h0] at he
        exact he ▸ hj
      · have h1 : (S.erase j).card = 1 := by have hp := Finset.card_pos.mpr hN; omega
        obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
        have htf := hsub' (ht.symm ▸ Finset.mem_singleton_self t)
        have he := Finset.insert_erase hjS
        rw [ht] at he
        exact he ▸ hp t htf
    · exact hD hF (fun t ht => (Finset.mem_insert.mp (hsub ht)).resolve_left (fun he => hjS (he ▸ ht)))

/-- The coordinates of an existing face that cannot coexist with an outside
coordinate in a flag family. -/
def flagLayerForbiddenNeighbors {α : Type*} [DecidableEq α] (D : Set (Finset α))
    (A : Finset α) (j : α) : Finset α :=
  A.filter (fun t => ({j, t} : Finset α) ∉ D)

private theorem scaleThreeReplacement_translate {α : Type*} [DecidableEq α]
    {A P : Finset α} (hPA : P ⊆ A) {j : α} (hj : j ∉ A) :
    insert j P ∆ A = insert j (A \ P) := by
  ext t
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_sdiff]
  have h₁ : t ∈ P → t ∈ A := fun h => hPA h
  have h₂ : t = j → t ∉ A := fun h => h ▸ hj
  tauto

/-- An outside-coordinate replacement in the translated link of a flag
downset is allowed precisely when its deleted set contains all forbidden
neighbors and the outside coordinate is itself present. -/
theorem flagLayer_replacement_mem_iff {α : Type*} [DecidableEq α] {D : Set (Finset α)}
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2)
    {A P : Finset α} (hA : A ∈ D) (hPA : P ⊆ A) {j : α} (hj : j ∉ A) :
    insert j P ∆ A ∈ D ↔ ({j} : Finset α) ∈ D ∧ flagLayerForbiddenNeighbors D A j ⊆ P := by
  rw [scaleThreeReplacement_translate hPA hj,
    flagDownset_insert_mem_iff hD hflag (hD hA Finset.sdiff_subset)]
  apply and_congr_right'
  constructor
  · intro h t ht
    obtain ⟨htA, hPair⟩ := Finset.mem_filter.mp ht
    by_contra htP
    exact hPair (h t (Finset.mem_sdiff.mpr ⟨htA, htP⟩))
  · intro h t ht
    obtain ⟨htA, htP⟩ := Finset.mem_sdiff.mp ht
    by_contra hPair
    exact htP (h (Finset.mem_filter.mpr ⟨htA, hPair⟩))


/-- The translated link layer restricted to vertices of the given downset. -/
def scaleThreeFlagLinkThroughLayer {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (A : Finset α) (j : α) : Set (Finset α) :=
  {F | F ∈ scaleThreeLinkThroughLayer A j ∧ F ∆ A ∈ D}

/-- The restricted link before its current outside-coordinate layer. -/
def scaleThreeFlagLinkBeforeLayer {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (A : Finset α) (j : α) : Set (Finset α) :=
  {F | F ∈ scaleThreeLinkBeforeLayer A j ∧ F ∆ A ∈ D}

/-- For a new vertex of the layer, membership is determined by the
outside singleton and the forbidden neighbors in its deleted coordinates. -/
theorem scaleThreeFlagLink_new_mem_iff {α : Type*} [LinearOrder α] {D : Set (Finset α)}
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2) {A F : Finset α}
    (hA : A ∈ D) {j : α} (hj : j ∉ A) (hF : F ∈ scaleThreeLinkThroughLayer A j)
    (hNew : F ∉ scaleThreeLinkBeforeLayer A j) :
    F ∈ scaleThreeFlagLinkThroughLayer D A j ↔ ({j} : Finset α) ∈ D ∧
      flagLayerForbiddenNeighbors D A j ⊆ F.erase j := by
  have hjF := scaleThree_layer_new_pos hF hNew
  have hP := (scaleThree_layer_erase hj hF.1 hjF).1
  change (F ∈ scaleThreeLinkThroughLayer A j ∧ F ∆ A ∈ D) ↔ _
  rw [and_iff_right hF]
  have h := flagLayer_replacement_mem_iff hD hflag hA hP hj
  rwa [Finset.insert_erase hjF] at h

/-- A constrained outside-coordinate layer of a flag link adds no faces
outside the star cluster of the preceding vertices. -/
theorem scaleThreeFlagLinkLayer_constrained_isStar {α : Type*} [LinearOrder α] {D : Set (Finset α)}
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2) {A : Finset α} (hA : A ∈ D)
    {j : α} (hj : j ∉ A) (hConstrained : ({j} : Finset α) ∉ D ∨ (flagLayerForbiddenNeighbors D A j).Nonempty)
    {F : Finset (scaleThreeFlagLinkThroughLayer D A j)}
    (hF : F ∈ scaleThreeRipsComplex (scaleThreeFlagLinkThroughLayer D A j)) :
    starClusterFace (scaleThreeRipsGraph (scaleThreeFlagLinkThroughLayer D A j))
      {v | v.val ∈ scaleThreeFlagLinkBeforeLayer D A j} F := by
  let V := scaleThreeFlagLinkThroughLayer D A j
  let G := scaleThreeRipsGraph V
  by_cases h : ∃ v ∈ F, v.val ∈ scaleThreeFlagLinkBeforeLayer D A j
  · obtain ⟨v, hv, hOld⟩ := h
    exact ⟨v, hOld, by simpa only [Finset.insert_eq_of_mem hv] using hF.2⟩
  have hnew (v : V) (hv : v ∈ F) : v.val ∉ scaleThreeLinkBeforeLayer A j :=
    fun hOld => h ⟨v, hv, hOld, v.prop.2⟩
  have hAllows (v : V) (hv : v ∈ F) : ({j} : Finset α) ∈ D ∧
      flagLayerForbiddenNeighbors D A j ⊆ v.val.erase j :=
    (scaleThreeFlagLink_new_mem_iff hD hflag hA hj v.prop.1 (hnew v hv)).mp v.prop
  rcases hConstrained with hJ | hR
  · obtain ⟨v, hv⟩ := hF.1
    exact (hJ (hAllows v hv).1).elim
  · obtain ⟨t, ht⟩ := hR
    have htA := (Finset.mem_filter.mp ht).1
    let W := ({t} : Finset α)
    have hWA : W ⊆ A := Finset.singleton_subset_iff.mpr htA
    have hW : W ∈ scaleThreeFlagLinkBeforeLayer D A j := by
      refine ⟨⟨Or.inl ⟨hWA, Finset.singleton_nonempty _, by simp [W]⟩,
        fun i hi hiA => (hiA (hWA hi)).elim⟩, ?_⟩
      rw [symmDiff_of_le hWA]
      exact hD hA Finset.sdiff_subset
    let w : V := ⟨W, scaleThree_layer_before_subset A j hW.1, hW.2⟩
    refine ⟨w, hW, ?_⟩
    change G.IsClique ((insert w F : Finset V) : Set V)
    rw [Finset.coe_insert, G.isClique_insert]
    refine ⟨hF.2, fun v hv hne => ⟨hne, ?_⟩⟩
    have htV := Finset.mem_of_mem_erase ((hAllows v hv).2 ht)
    have hsub : W ⊆ v.val := Finset.singleton_subset_iff.mpr htV
    change (W ∆ v.val).card ≤ 3
    rw [symmDiff_of_le hsub]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (scaleThreeTranslatedLink_vertex_bound v.prop.1.1).2


/-- The contribution of a flag link layer is the full layer count exactly
when its outside coordinate is allowed and conflicts with no coordinate
of the apex. -/
def scaleThreeFlagLinkLayerSphereCount (D : Set (Finset α)) (A : Finset α) (j : α) : ℕ :=
  if ({j} : Finset α) ∈ D ∧ flagLayerForbiddenNeighbors D A j = ∅ then
    scaleThreeLinkLayerSphereCount A j else 0

/-- The sum of the three-sphere contributions in the flag link. -/
def scaleThreeFlagTranslatedLinkSphereCount (D : Set (Finset α)) (A : Finset α) : ℕ :=
  ∑ j, scaleThreeFlagLinkLayerSphereCount D A j

/-- Faces of a translated downset link that avoid the marked six-simplex interiors. -/
def scaleThreeDownsetLinkFaces (D : Set (Finset α)) (A : Finset α) (F : Finset (Finset α)) : Prop :=
  scaleThreeShellAvoids A F ∧ ∀ v ∈ F, v ∆ A ∈ D

omit [Fintype α] in
private theorem scaleThreeDownsetLinkFaces_mono {D : Set (Finset α)} {F T : Finset (Finset α)}
    (hF : scaleThreeDownsetLinkFaces D A F) (hTF : T ⊆ F) : scaleThreeDownsetLinkFaces D A T :=
  ⟨fun S hS j hj hjS hsub => hF.1 S hS j hj hjS (hsub.trans hTF), fun v hv => hF.2 v (hTF hv)⟩

omit [Fintype α] in
private theorem scaleThreeDownsetLinkFaces_insert {D : Set (Finset α)} (hj : j ∉ A)
    {F : Finset (LayerVertices A j)} {c : LayerVertices A j}
    (hF : scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) (hc : c.val ∆ A ∈ D)
    (hnew : ∃ v ∈ F, j ∈ v.val)
    (hface : insert c F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) :
    scaleThreeDownsetLinkFaces D A ((insert c F).image Subtype.val) := by
  obtain ⟨v, hv, hjv⟩ := hnew
  refine ⟨scaleThreeShellTrim_of_new A hj _ hface ⟨v, Finset.mem_insert_of_mem hv, hjv⟩, ?_⟩
  rw [Finset.image_insert]
  exact fun x hx => (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸ hc) (hF.2 x)

private theorem scaleThreeDownsetLinkLayer_mixedWedge_of_retains_new
    {D : Set (Finset α)} [DecidablePred (· ∈ D)]
    (hD : DownClosed D) (hA : A ∈ D) (hj : j ∉ A)
    (Q : Finset (Finset α) → Prop)
    (hLower : ∀ ⦃F T⦄, Q F → T ⊆ F → Q T)
    (hNew : ∀ F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j),
      (∀ v ∈ F, v.val ∆ A ∈ D) →
      (∃ v ∈ F, j ∈ v.val) → Q (F.image Subtype.val))
    (a b : ℕ)
    (eOld : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => Q (F.image Subtype.val) ∧ ∀ v ∈ F.image Subtype.val, v ∆ A ∈ D) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => Q (F.image Subtype.val) ∧ ∀ v ∈ F.image Subtype.val, v ∆ A ∈ D) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + scaleThreeReplacementLayerCount D A j))) := by
  let S := scaleThreeReplacementSingletons D A j
  let H : Finset (LayerUpper A j) := univ.filter (fun c => c.val ∈ S)
  let B : Finset (LayerTriangle A) :=
    univ.filter (fun T => ∀ P ∈ T.val.powersetCard 2, insert j (A \ P) ∈ D)
  have hUpperLabel {c : LayerUpper A j} : c ∈ H ↔ c.val ∈ S := by simp [H]
  have hUpperOf (i : α) (hi : i ∈ S) : i ∈ A.filter (j < ·) := by
    obtain ⟨hiA, hiJ, _⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiA, hiJ⟩
  have hUpperMem (c : LayerUpper A j) : c ∈ H ↔ (layerUpperVertex hj c).val ∆ A ∈ D := by
    rw [hUpperLabel]
    change c.val ∈ S ↔ insert j {c.val} ∆ A ∈ D
    rw [scaleThreeReplacement_translate (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp c.prop).1) hj,
      Finset.sdiff_singleton_eq_erase]
    simp [S, scaleThreeReplacementSingletons, (Finset.mem_filter.mp c.prop).1, (Finset.mem_filter.mp c.prop).2]
  have hPairMem (T : LayerTriangle A) (P : T.val.powersetCard 2) :
      (layerPairVertex hj T P).val ∆ A ∈ D ↔ insert j (A \ P.val) ∈ D := by
    change insert j P.val ∆ A ∈ D ↔ _
    rw [scaleThreeReplacement_translate ((Finset.mem_powersetCard.mp P.prop).1.trans T.prop.1) hj]
  have hTriangleMem {T : LayerTriangle A} :
      T ∈ B ↔ ∀ P ∈ T.val.powersetCard 2, insert j (A \ P) ∈ D := by simp [B]
  have hTriples {T : Finset α} : T ∈ scaleThreeReplacementTriples D A j ↔
      (T ⊆ A ∧ T.card = 3) ∧ Disjoint T S ∧ ∀ P ∈ T.powersetCard 2, insert j (A \ P) ∈ D := by
    simp only [scaleThreeReplacementTriples, Finset.mem_filter, Finset.mem_powersetCard, S]
  have hKeep {T : LayerTriangle A} : T ∈ layerKeptTriangles H B ↔
      T.val ∈ scaleThreeReplacementTriples D A j := by
    simp only [layerKeptTriangles, Finset.mem_filter, hTriples, hTriangleMem, T.prop, true_and, Finset.disjoint_left]
    constructor
    · rintro ⟨hp, hd⟩
      exact ⟨fun i hiT hiS => hd ⟨i, hUpperOf i hiS⟩ (hUpperLabel.mpr hiS) hiT, hp⟩
    · rintro ⟨hd, hp⟩
      exact ⟨hp, fun i hiH hiT => hd hiT (hUpperLabel.mp hiH)⟩
  have hCard : (layerKeptTriangles H B).card = (scaleThreeReplacementTriples D A j).card := by
    apply Finset.card_bij (fun T _ => T.val)
    · exact fun _ hT => hKeep.mp hT
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro T hT
      exact ⟨⟨T, (hTriples.mp hT).1⟩, hKeep.mpr hT, rfl⟩
  have hNonempty : H.Nonempty ↔ S.Nonempty :=
    ⟨fun ⟨c, hc⟩ => ⟨c.val, hUpperLabel.mp hc⟩,
      fun ⟨i, hi⟩ => ⟨⟨i, hUpperOf i hi⟩, hUpperLabel.mpr hi⟩⟩
  have hCount : (if H.Nonempty then (layerKeptTriangles H B).card else 0) =
      scaleThreeReplacementLayerCount D A j := by
    simp [hNonempty, hCard, scaleThreeReplacementLayerCount, hj, S]
  let allowed (F : Finset (Finset α)) := Q F ∧ ∀ v ∈ F, v ∆ A ∈ D
  have hInsert {F : Finset (LayerVertices A j)} {c : LayerVertices A j}
      (hF : allowed (F.image Subtype.val)) (hc : c.val ∆ A ∈ D)
      (hnew : ∃ v ∈ F, j ∈ v.val)
      (hface : insert c F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)) :
      allowed ((insert c F).image Subtype.val) := by
    have hMem (v : LayerVertices A j) (hv : v ∈ insert c F) : v.val ∆ A ∈ D :=
      (Finset.mem_insert.mp hv).elim (fun h => h.symm ▸ hc)
        (fun h => hF.2 _ (Finset.mem_image_of_mem _ h))
    refine ⟨hNew _ hface hMem (by
      obtain ⟨v, hv, hjv⟩ := hnew
      exact ⟨v, Finset.mem_insert_of_mem hv, hjv⟩), ?_⟩
    rintro _ hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hMem v hv
  rw [← hCount]
  exact scaleThreeLinkLayer_mixedWedge_restricted A hj H B allowed
    (fun {_ _} h hsub => ⟨hLower h.1 hsub, fun v hv => h.2 v (hsub hv)⟩)
    (fun {_ _} hf hc => hInsert hf (by
      rw [symmDiff_of_le hc]
      exact hD hA Finset.sdiff_subset))
    (fun _ c hf hc => hInsert hf ((hUpperMem c).mp hc))
    (fun _ hf c hc => (hUpperMem c).mpr (hf.2 _ (Finset.mem_image_of_mem _ hc)))
    (fun _ hf T hT => hTriangleMem.mpr fun P hP => by
      have hVertex : layerPairVertex hj T ⟨P, hP⟩ ∈ layerTrianglePairs hj T :=
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      exact (hPairMem T ⟨P, hP⟩).mp (hf.2 _ (Finset.mem_image_of_mem _ (hT hVertex))))
    (fun T hT c hc => by
      let F := layerTetrahedron hj T c
      have hMem (v : LayerVertices A j) (hv : v ∈ F) : v.val ∆ A ∈ D := by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (hUpperMem c).mp hc
        · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hv
          exact (hPairMem T P).mpr (hTriangleMem.mp hT P.val P.prop)
      have hUpper : layerUpperVertex hj c ∈ F := Finset.mem_insert_self _ _
      refine ⟨hNew F (layerTetrahedron_face hj T c) hMem
        ⟨_, hUpper, layerTetrahedron_outside hj T c _ hUpper⟩, ?_⟩
      rintro _ hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hMem v hv)
    a b eOld

/-- Adding a replacement layer of a downset preserves the existing sphere summands
and adds a three-sphere for each counted replacement triangle. -/
theorem scaleThreeDownsetLinkLayer_trim_mixedWedge {D : Set (Finset α)} [DecidablePred (· ∈ D)]
    (hD : DownClosed D) (hA : A ∈ D) (hj : j ∉ A) (a b : ℕ)
    (eOld : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + scaleThreeReplacementLayerCount D A j))) := by
  exact scaleThreeDownsetLinkLayer_mixedWedge_of_retains_new hD hA hj (scaleThreeShellAvoids A)
    (fun {_ _} h hsub S hS i hi hiS hmark => h S hS i hi hiS (hmark.trans hsub))
    (fun F hF _ => scaleThreeShellTrim_of_new A hj F hF) a b eOld

/-- Arbitrary maximal faces of the full translated downset link may be
removed before adding the layer, provided their vertices are deletions.
The same removal predicate is used before and through the layer. -/
theorem scaleThreeDownsetLinkLayer_remove_maximal_deletion_faces
    {D : Set (Finset α)} [DecidablePred (· ∈ D)]
    (hD : DownClosed D) (hA : A ∈ D) (hj : j ∉ A) (R : Set (Finset (Finset α)))
    (hDeletion : ∀ T ∈ R, ∀ v ∈ T, v ⊆ A)
    (hMax : ∀ T ∈ R, ∀ F : Finset (Finset α),
      (∀ v ∈ F, v ∈ scaleThreeTranslatedLink A ∧ v ∆ A ∈ D) →
      (F : Set (Finset α)).Pairwise (fun u v => (u ∆ v).card ≤ 3) → T ⊆ F → F = T)
    (a b : ℕ)
    (eOld : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => (∀ T ∈ R, ¬ T ⊆ F.image Subtype.val) ∧
          ∀ v ∈ F.image Subtype.val, v ∆ A ∈ D) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => (∀ T ∈ R, ¬ T ⊆ F.image Subtype.val) ∧
          ∀ v ∈ F.image Subtype.val, v ∆ A ∈ D) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + scaleThreeReplacementLayerCount D A j))) := by
  refine scaleThreeDownsetLinkLayer_mixedWedge_of_retains_new hD hA hj
    (fun F => ∀ T ∈ R, ¬ T ⊆ F)
    (fun {_ _} h hsub T hT hTF => h T hT (hTF.trans hsub)) ?_ a b eOld
  intro F hF hDmem hNew T hT hsub
  have hVertices (v : Finset α) (hv : v ∈ F.image Subtype.val) :
      v ∈ scaleThreeTranslatedLink A ∧ v ∆ A ∈ D := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨w.prop.1, hDmem w hw⟩
  have hPairwise : (↑(F.image Subtype.val) : Set (Finset α)).Pairwise
      (fun u v => (u ∆ v).card ≤ 3) := by
    intro u hu v hv hne
    obtain ⟨u', hu', hU⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', hV⟩ := Finset.mem_image.mp hv
    have hne' : u' ≠ v' := fun he => hne (hU.symm.trans ((congrArg Subtype.val he).trans hV))
    have hClique := (mem_cliqueComplex_iff _ _).mp hF
    rw [← hU, ← hV]
    exact (hClique.2 hu' hv' hne').2
  have hEq := hMax T hT (F.image Subtype.val) hVertices hPairwise hsub
  obtain ⟨v, hv, hjv⟩ := hNew
  exact hj (hDeletion T hT v.val (hEq ▸ Finset.mem_image_of_mem _ hv) hjv)

omit [Fintype α] in
private theorem scaleThreeFlagLinkLayer_constrained_ambientStar {D : Set (Finset α)} (hD : DownClosed D)
    (hflag : MinimalNonfaceSizeBound D 2) (hA : A ∈ D) (hj : j ∉ A)
    (hConstrained : ({j} : Finset α) ∉ D ∨ (flagLayerForbiddenNeighbors D A j).Nonempty)
    {F : Finset (LayerVertices A j)} (hF : F ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
    (hMem : ∀ v ∈ F, v.val ∆ A ∈ D) : layerStar A j F := by
  let V := scaleThreeFlagLinkThroughLayer D A j
  let e (v : V) : LayerVertices A j := ⟨v.val, v.prop.1⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun x : LayerVertices A j => x.val) h)
  let w (v : F) : V := ⟨v.val.val, v.val.prop, hMem v.val v.prop⟩
  let T := F.attach.image w
  have ht : T.image e = F := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
      exact y.prop
    · intro hx
      exact Finset.mem_image.mpr ⟨w ⟨x, hx⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), rfl⟩
  have hImage := cliqueComplex_image_face_iff (scaleThreeRipsGraph V)
    (scaleThreeRipsGraph (scaleThreeLinkThroughLayer A j)) e he
    (fun x y => and_congr_left' (not_congr he.eq_iff))
  have hT := (hImage T).mp (ht.symm ▸ hF)
  obtain ⟨v, hv, hc⟩ := scaleThreeFlagLinkLayer_constrained_isStar hD hflag hA hj hConstrained hT
  have hInsert : (insert v T).image e ∈ scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j) :=
    (hImage _).mpr ⟨Finset.insert_nonempty _ _, hc⟩
  rw [Finset.image_insert, ht] at hInsert
  exact ⟨e v, hv.1, hInsert.2⟩

private theorem scaleThreeFlagLinkLayer_trim_mixedWedge {D : Set (Finset α)} (hD : DownClosed D)
    (hflag : MinimalNonfaceSizeBound D 2) (hA : A ∈ D) (hj : j ∉ A) (a b : ℕ)
    (eOld : realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkBeforeLayer A j))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a) (sphereBouquetBasepoint 3 b)) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 6 a)
        (sphereBouquetBasepoint 3 (b + scaleThreeFlagLinkLayerSphereCount D A j))) := by
  let V := LayerVertices A j
  let K := scaleThreeRipsComplex (scaleThreeLinkThroughLayer A j)
  let Q := scaleThreeDownsetLinkFaces D A
  let P (F : Finset V) := Q (F.image Subtype.val)
  have hCore (v : V) (hv : v.val ⊆ A) : v.val ∆ A ∈ D := by
    rw [symmDiff_of_le hv]
    exact hD hA Finset.sdiff_subset
  have hAll (F : Finset V) (hF : P F) (c : V) (hc : c.val ∆ A ∈ D)
      (hnew : ∃ v ∈ F, j ∈ v.val) (hface : insert c F ∈ K) : P (insert c F) :=
    scaleThreeDownsetLinkFaces_insert hj hF hc hnew hface
  by_cases hFree : ({j} : Finset α) ∈ D ∧ flagLayerForbiddenNeighbors D A j = ∅
  · have hNew (v : V) (hjv : j ∈ v.val) : v.val ∆ A ∈ D := by
      have hn : v.val ∉ scaleThreeLinkBeforeLayer A j := fun hv => (lt_irrefl _) (hv.2 j hjv hj)
      exact ((scaleThreeFlagLink_new_mem_iff hD hflag hA hj v.prop hn).mpr
        ⟨hFree.1, by rw [hFree.2]; exact Finset.empty_subset _⟩).2
    have hSmall (F : Finset V) (hCard : F.card ≤ 4) (hOut : ∀ v ∈ F, j ∈ v.val) : P F := by
      refine ⟨scaleThreeShellTrim_small (show F.card < 7 from by omega), ?_⟩
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hNew v (hOut v hv)
    rw [scaleThreeFlagLinkLayerSphereCount, ite_eq_left hFree]
    exact scaleThreeLinkLayer_mixedWedge_onFaces_of_insert A hj Q
      (fun {_ _} => scaleThreeDownsetLinkFaces_mono) hSmall (fun {F c} hF hc =>
          hAll F hF c (hc.elim (hCore c) (hNew c)))
      a b eOld
  · have hConstrained : ({j} : Finset α) ∉ D ∨ (flagLayerForbiddenNeighbors D A j).Nonempty := by
      by_cases h : ({j} : Finset α) ∈ D
      · exact Or.inr (Finset.nonempty_iff_ne_empty.mpr (fun he => hFree ⟨h, he⟩))
      · exact Or.inl h
    obtain ⟨e⟩ := scaleThreeLinkLayer_starCluster_onFaces A hj Q
      (fun {_ _} => scaleThreeDownsetLinkFaces_mono) (fun {F c} hF hc => hAll F hF c (hCore c hc))
    have hStar (x : realizationOnFaces K P) : layerStar A j x.val.val.weights.support :=
      scaleThreeFlagLinkLayer_constrained_ambientStar hD hflag hA hj hConstrained x.val.prop
        (fun v hv => x.prop.2 v.val (Finset.mem_image_of_mem _ hv))
    let incl : realizationOnFaces K P ≃ₜ realizationOnFaces K (fun F => layerStar A j F ∧ P F) :=
      ⟨⟨fun x => ⟨x.val, hStar x, x.prop⟩, fun x => ⟨x.val, x.prop.2⟩, fun _ => rfl, fun _ => rfl⟩,
        continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
    rw [scaleThreeFlagLinkLayerSphereCount, ite_eq_right hFree, Nat.add_zero]
    exact ⟨incl.toHomotopyEquiv.trans (e.trans eOld)⟩

private def scaleThreeDownsetDeletionShell_trim_equiv {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) {A : Finset (Fin n)} (hA : A ∈ D) (hAn : A.Nonempty) :
    realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) ≃ₕ SphereBouquet 6 0 := by
  let Q := scaleThreeDownsetLinkFaces D A
  let X := realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A)) (scaleThreeShellTrim A)
  let Y := realizationOnFaces (scaleThreeRipsComplex (scaleThreeLinkDeletionShell A))
    (fun F => Q (F.image Subtype.val))
  have hValid (x : X) : ∀ v ∈ x.val.val.weights.support.image Subtype.val, v ∆ A ∈ D := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [symmDiff_of_le w.prop.1]
    exact hD hA Finset.sdiff_subset
  let eq : Y ≃ₜ X :=
    ⟨⟨fun x => ⟨x.val, x.prop.1⟩, fun x => ⟨x.val, x.prop, hValid x⟩, fun _ => rfl, fun _ => rfl⟩,
      continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  let : ContractibleSpace X := scaleThreeLinkDeletionShell_trim_contractible A hAn
  exact eq.toHomotopyEquiv.trans (ContractibleSpace.hequiv_unit X).some

/-- The trimmed translated link in a downset is a bouquet of three-spheres
with the counted replacement-layer contributions. -/
theorem scaleThreeDownsetTranslatedLink_trim_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (hD : DownClosed D) {A : Finset (Fin n)} (hA : A ∈ D)
    (hAn : A.Nonempty) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) ≃ₕ
      SphereBouquet 3 (scaleThreeReplacementLinkCount D A)) := by
  obtain ⟨e⟩ := scaleThreeTranslatedLink_mixedWedge_of_layerSteps A (scaleThreeDownsetLinkFaces D A)
    (scaleThreeReplacementLayerCount D A) (fun j hj => by simp [scaleThreeReplacementLayerCount, hj])
    0 (fun j hj b => scaleThreeDownsetLinkLayer_trim_mixedWedge hD hA hj 0 b)
    (scaleThreeDownsetDeletionShell_trim_equiv hD hA hAn)
  exact ⟨e.trans (pointedWedgeUnitHomeomorph (sphereBouquetBasepoint 3
    (scaleThreeReplacementLinkCount D A))).toHomotopyEquiv⟩

/-- In a flag downset, the translated link with its marked six-simplex
interiors removed is a bouquet of three-spheres with the permitted layer
count. -/
theorem scaleThreeFlagTranslatedLink_trim_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) (hflag : MinimalNonfaceSizeBound D 2) {A : Finset (Fin n)} (hA : A ∈ D)
    (hAn : A.Nonempty) :
    Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) ≃ₕ
      SphereBouquet 3 (scaleThreeFlagTranslatedLinkSphereCount D A)) := by
  let Q := scaleThreeDownsetLinkFaces D A
  let eBase := scaleThreeDownsetDeletionShell_trim_equiv hD hA hAn
  obtain ⟨e⟩ := scaleThreeTranslatedLink_mixedWedge_of_layerSteps A Q (scaleThreeFlagLinkLayerSphereCount D A)
    (fun j hj => by simp [scaleThreeFlagLinkLayerSphereCount, scaleThreeLinkLayerSphereCount, hj])
    0 (fun j hj b => scaleThreeFlagLinkLayer_trim_mixedWedge hD hflag hA hj 0 b) eBase
  exact ⟨e.trans (pointedWedgeUnitHomeomorph (sphereBouquetBasepoint 3
    (scaleThreeFlagTranslatedLinkSphereCount D A))).toHomotopyEquiv⟩


private def scaleThreeOrderedMarkedLabels (U : Finset α) (i : ShellMarkIndex U) :
    Finset (Finset α) :=
  (scaleThreeShellMarker i.val.1 i.val.2).image (fun F => F ∆ U)

private theorem scaleThreeOrderedMarkedLabels_mem_self (U : Finset α) (i : ShellMarkIndex U) :
    U ∈ scaleThreeOrderedMarkedLabels U i := by
  refine Finset.mem_image.mpr ⟨∅, Finset.mem_insert_self _ _, ?_⟩
  exact bot_symmDiff U

private theorem scaleThreeOrderedMarkedLabels_source {U F : Finset α} (i : ShellMarkIndex U)
    (hF : F ∈ scaleThreeShellMarker i.val.1 i.val.2) : F ⊆ U := by
  obtain ⟨hT, _, hj, _⟩ := scaleThreeShellMarkIndex_spec i
  rcases Finset.mem_insert.mp hF with rfl | hf
  · exact Finset.empty_subset _
  · exact scaleThreeShellSevenFacet_inside hT hj hf

private theorem scaleThreeOrderedMarkedLabels_subset {U X : Finset α} (i : ShellMarkIndex U)
    (hX : X ∈ scaleThreeOrderedMarkedLabels U i) : X ⊆ U := by
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hX
  rw [symmDiff_of_le (scaleThreeOrderedMarkedLabels_source i hF)]
  exact Finset.sdiff_subset

private theorem scaleThreeOrderedMarkedLabels_key_le {U X : Finset α} (i : ShellMarkIndex U)
    (hX : X ∈ scaleThreeOrderedMarkedLabels U i) :
    scaleThreeFiltrationKey X ≤ scaleThreeFiltrationKey U := by
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hX
  rcases F.eq_empty_or_nonempty with rfl | h
  · change scaleThreeFiltrationKey (⊥ ∆ U) ≤ scaleThreeFiltrationKey U
    rw [bot_symmDiff]
  · exact (show scaleThreeFiltrationKey (F ∆ U) < scaleThreeFiltrationKey U from
      scaleThreeCoreVertex_earlier (scaleThreeOrderedMarkedLabels_source i hF) h).le

private theorem scaleThreeOrderedMarkedLabels_card (U : Finset α) (i : ShellMarkIndex U) :
    (scaleThreeOrderedMarkedLabels U i).card = 8 := by
  obtain ⟨_, hT, _, hj⟩ := scaleThreeShellMarkIndex_spec i
  have hjT : i.val.2 ∉ i.val.1 := fun h => (lt_irrefl _) (hj _ h)
  have he : (∅ : Finset α) ∉ scaleThreeShellSevenFacet i.val.1 i.val.2 := by
    intro h
    rcases Finset.mem_insert.mp h with he | he
    · have hZero : i.val.1.card = 0 := by rw [← he]; simp
      omega
    · obtain ⟨P, _, _, _, hp⟩ := mem_scaleThreeShellSixFacet.mp he
      exact (Finset.insert_nonempty _ _).ne_empty hp.symm
  have hinj : Function.Injective (fun F : Finset α => F ∆ U) := fun F H h => by
    simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ U) h
  rw [scaleThreeOrderedMarkedLabels, Finset.card_image_of_injective _ hinj]
  change (insert ∅ (scaleThreeShellSevenFacet i.val.1 i.val.2)).card = 8
  rw [Finset.card_insert_of_notMem he, scaleThreeShellSevenFacet_card hT hjT]

private theorem scaleThreeOrderedMarkedLabels_diameter {U X Y : Finset α} (i : ShellMarkIndex U)
    (hX : X ∈ scaleThreeOrderedMarkedLabels U i) (hY : Y ∈ scaleThreeOrderedMarkedLabels U i) :
    (X ∆ Y).card ≤ 3 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
  obtain ⟨_, hT, _, hj⟩ := scaleThreeShellMarkIndex_spec i
  rw [symmDiff_toggle_pair]
  exact scaleThreeShellMarker_diameter hT (fun h => (lt_irrefl _) (hj _ h)) hx hy

private theorem scaleThreeOrderedMarkedLabels_far {U X : Finset α} (i : ShellMarkIndex U)
    (hX : X ∉ scaleThreeOrderedMarkedLabels U i) :
    ∃ Y ∈ scaleThreeOrderedMarkedLabels U i, 3 < (X ∆ Y).card := by
  have hOff : X ∆ U ∉ scaleThreeShellMarker i.val.1 i.val.2 :=
    fun h => hX (Finset.mem_image.mpr ⟨X ∆ U, h, symmDiff_symmDiff_cancel_right U X⟩)
  obtain ⟨_, hT, _, hj⟩ := scaleThreeShellMarkIndex_spec i
  obtain ⟨Y, hY, hDist⟩ := scaleThreeShellMarker_maximal hT (fun h => (lt_irrefl _) (hj _ h)) hOff
  refine ⟨Y ∆ U, Finset.mem_image_of_mem _ hY, ?_⟩
  rwa [← symmDiff_toggle_pair (X ∆ U) Y U, symmDiff_symmDiff_cancel_right] at hDist

private theorem scaleThreeOrderedMarkedLabels_maximal {U : Finset α} (i : ShellMarkIndex U)
    {D' : Set (Finset α)} {F : Finset D'} (hF : F ∈ scaleThreeRipsComplex D')
    (hi : scaleThreeOrderedMarkedLabels U i ⊆ F.image Subtype.val) :
    F.image Subtype.val = scaleThreeOrderedMarkedLabels U i := by
  apply Finset.Subset.antisymm _ hi
  intro X hx
  obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hx
  by_contra hn
  obtain ⟨Y, hY, hd⟩ := scaleThreeOrderedMarkedLabels_far i hn
  obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp (hi hY)
  have hxy : x ≠ y := fun he => hn (he.symm ▸ hY)
  exact (not_lt_of_ge (hF.2 hxF hyF hxy).2) hd

private def scaleThreeOrderedMarkAvoids (D : Set (Finset α)) (F : Finset (Finset α)) : Prop :=
  ∀ U ∈ D, ∀ i : ShellMarkIndex U, ¬ scaleThreeOrderedMarkedLabels U i ⊆ F

private theorem scaleThreeOrderedMarkAvoids_mono {D : Set (Finset α)} {F T : Finset (Finset α)}
    (h : scaleThreeOrderedMarkAvoids D F) (ht : T ⊆ F) : scaleThreeOrderedMarkAvoids D T :=
  fun U hu i hi => h U hu i (hi.trans ht)

private theorem scaleThreeOrderedMarkAvoids_small {D D' : Set (Finset α)} {F : Finset D'} (hF : F.card < 8) :
    scaleThreeOrderedMarkAvoids D (F.image Subtype.val) := by
  intro U hu i hi
  have hc := (Finset.card_le_card hi).trans Finset.card_image_le
  rw [scaleThreeOrderedMarkedLabels_card] at hc
  omega

/-- The subcomplex of a downset with the order-selected eight-vertex
coordinate cube facets removed, retaining their boundaries. -/
def scaleThreeOrderMarkedComplex (D : Set (Finset α)) : AbstractSimplicialComplex D :=
  faceRestrictedComplex (scaleThreeRipsComplex D) (fun F => scaleThreeOrderedMarkAvoids D (F.image Subtype.val))
    (fun {_ _} _ hp ht _ => scaleThreeOrderedMarkAvoids_mono hp (Finset.image_subset_image ht))
    (fun _ => scaleThreeOrderedMarkAvoids_small (by simp))

/-- The complement obtained by marking a facet of each coordinate four-cube
using the ground-set order. -/
abbrev scaleThreeOrderMarkedCubeComplement (D : Set (Finset α)) :=
  geometricRealization (scaleThreeOrderMarkedComplex D)

private def scaleThreeOrderMarkedPrefixComplex (D D' : Set (Finset α)) : AbstractSimplicialComplex D' :=
  faceRestrictedComplex (scaleThreeRipsComplex D') (fun F => scaleThreeOrderedMarkAvoids D (F.image Subtype.val))
    (fun {_ _} _ hp ht _ => scaleThreeOrderedMarkAvoids_mono hp (Finset.image_subset_image ht))
    (fun _ => scaleThreeOrderedMarkAvoids_small (by simp))


private def scaleThreeFlagPrefix (D : Set (Finset α)) (A : Finset α) : Set (Finset α) :=
  D ∩ scaleThreePrefix A

private def scaleThreeFlagEarlier (D : Set (Finset α)) (A : Finset α) : Set (Finset α) :=
  D ∩ scaleThreeEarlierFamily A

private def scaleThreeFlagPrefixApex {D : Set (Finset α)} {A : Finset α} (hA : A ∈ D) :
    scaleThreeFlagPrefix D A :=
  ⟨A, hA, le_rfl (a := scaleThreeFiltrationKey A)⟩

private def scaleThreeFlagTranslatedLink (D : Set (Finset α)) (A : Finset α) : Set (Finset α) :=
  {F | F ∈ scaleThreeTranslatedLink A ∧ F ∆ A ∈ D}

private def scaleThreeFlagTranslatedMarkedLinkComplex (D : Set (Finset α)) (A : Finset α) :
    AbstractSimplicialComplex (scaleThreeFlagTranslatedLink D A) :=
  faceRestrictedComplex (scaleThreeRipsComplex (scaleThreeFlagTranslatedLink D A)) (scaleThreeShellTrim A)
    (fun {_ _} _ hp ht _ => scaleThreeShellTrim_mono hp ht)
    (fun _ => scaleThreeShellTrim_small (by simp))

private def scaleThreeFlagPrefixLinkIso {D : Set (Finset α)} {A : Finset α} (hA : A ∈ D) :
    AbstractComplexIso (vertexLink (scaleThreeRipsComplex (scaleThreeFlagPrefix D A))
      (scaleThreeFlagPrefixApex hA)) (scaleThreeRipsComplex (scaleThreeFlagTranslatedLink D A)) := by
  let G := scaleThreeRipsGraph (scaleThreeFlagPrefix D A)
  let a := scaleThreeFlagPrefixApex hA
  let e : LinkVertex (cliqueComplex G) a ≃ scaleThreeFlagTranslatedLink D A :=
    { toFun := fun v => by
        have hv := (mem_cliqueLinkVertex_iff_adj G a v.val).mp v.prop
        have hvlt : scaleThreeFiltrationKey v.val.val < scaleThreeFiltrationKey A :=
          lt_of_le_of_ne v.val.prop.2 (fun h => hv.1 (Subtype.ext (scaleThreeFiltrationKey_injective h.symm)))
        exact ⟨v.val.val ∆ A, mem_scaleThreeTranslatedLink_iff.mpr ⟨hvlt, symmDiff_comm A v.val.val ▸ hv.2⟩,
          by simpa only [symmDiff_symmDiff_cancel_right] using v.val.prop.1⟩
      invFun := fun F => by
        have hF : (F.val ∆ A) ∆ A ∈ scaleThreeTranslatedLink A := by simpa using F.prop.1
        obtain ⟨hlt, hd⟩ := mem_scaleThreeTranslatedLink_iff.mp hF
        have hlt' : scaleThreeFiltrationKey (F.val ∆ A) < scaleThreeFiltrationKey A := hlt
        let v : scaleThreeFlagPrefix D A := ⟨F.val ∆ A, F.prop.2, hlt'.le⟩
        refine ⟨v, (mem_cliqueLinkVertex_iff_adj G a v).mpr ⟨?_, ?_⟩⟩
        · intro h
          have he : A = F.val ∆ A := congrArg Subtype.val h
          rw [← he] at hlt'
          exact (lt_irrefl _) hlt'
        · exact symmDiff_comm (F.val ∆ A) A ▸ hd
      left_inv := fun v => Subtype.ext (Subtype.ext (symmDiff_symmDiff_cancel_right A v.val.val))
      right_inv := fun v => Subtype.ext (symmDiff_symmDiff_cancel_right A v.val) }
  let g : G.induce {v | v ≠ a ∧ insert a ({v} : Finset (scaleThreeFlagPrefix D A)) ∈ cliqueComplex G} ≃g
      scaleThreeRipsGraph (scaleThreeFlagTranslatedLink D A) := by
    refine ⟨e, ?_⟩
    intro x y
    change (e x ≠ e y ∧ ((x.val.val ∆ A) ∆ (y.val.val ∆ A)).card ≤ 3) ↔
      (x.val ≠ y.val ∧ (x.val.val ∆ y.val.val).card ≤ 3)
    rw [symmDiff_toggle_pair]
    exact and_congr_left' (not_congr (e.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))
  refine ⟨e, fun S => ?_⟩
  exact ((cliqueComplexIsoOfGraphIso g).map_face_iff S).trans
    (Iff.of_eq (congrArg (fun L : AbstractSimplicialComplex (LinkVertex (cliqueComplex G) a) => S ∈ L)
      (vertexLink_cliqueComplex_eq G a).symm))

private def scaleThreeFlagPrefixMarkedDeletionIso {D : Set (Finset α)} {A : Finset α} (hA : A ∈ D) :
    AbstractComplexIso (vertexDeletion (scaleThreeOrderMarkedPrefixComplex D (scaleThreeFlagPrefix D A))
      (scaleThreeFlagPrefixApex hA)) (scaleThreeOrderMarkedPrefixComplex D (scaleThreeFlagEarlier D A)) := by
  let a := scaleThreeFlagPrefixApex hA
  let f : {v : scaleThreeFlagPrefix D A // v ≠ a} ≃ scaleThreeFlagEarlier D A :=
    ⟨fun v => ⟨v.val.val, v.val.prop.1,
        lt_of_le_of_ne v.val.prop.2 (fun h => v.prop (Subtype.ext (scaleThreeFiltrationKey_injective h)))⟩,
      fun v => ⟨⟨v.val, v.prop.1, (show scaleThreeFiltrationKey v.val < scaleThreeFiltrationKey A from v.prop.2).le⟩,
        fun h => (show scaleThreeFiltrationKey v.val < scaleThreeFiltrationKey A from v.prop.2).ne
          (congrArg (fun x : scaleThreeFlagPrefix D A => scaleThreeFiltrationKey x.val) h)⟩,
      fun _ => rfl, fun _ => rfl⟩
  let G := scaleThreeRipsGraph (scaleThreeFlagPrefix D A)
  let g : G.induce {v | v ≠ a} ≃g scaleThreeRipsGraph (scaleThreeFlagEarlier D A) := by
    refine ⟨f, ?_⟩
    intro u v
    change (f u ≠ f v ∧ (u.val.val ∆ v.val.val).card ≤ 3) ↔
      (u.val ≠ v.val ∧ (u.val.val ∆ v.val.val).card ≤ 3)
    exact and_congr_left' (not_congr (f.injective.eq_iff.trans Subtype.val_injective.eq_iff.symm))
  refine ⟨f, fun F => ?_⟩
  change (F.map f.toEmbedding ∈ scaleThreeRipsComplex (scaleThreeFlagEarlier D A) ∧
    scaleThreeOrderedMarkAvoids D ((F.map f.toEmbedding).image Subtype.val)) ↔
      (F.image Subtype.val ∈ cliqueComplex G ∧
        scaleThreeOrderedMarkAvoids D ((F.image Subtype.val).image Subtype.val))
  refine and_congr (((cliqueComplexIsoOfGraphIso g).map_face_iff F).trans ?_) ?_
  · simp [mem_cliqueComplex_iff, Finset.coe_image, SimpleGraph.isClique_induce_iff]
    intro _
    rfl
  · rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    rfl

private theorem scaleThreeShellSevenFacet_ne_empty_vertex (U : Finset α) (i : ShellMarkIndex U)
    {V : Finset α} (hV : V ∈ scaleThreeShellSevenFacet i.val.1 i.val.2) : V.Nonempty := by
  rcases Finset.mem_insert.mp hV with rfl | hv
  · have hc := (scaleThreeShellMarkIndex_spec i).2.1
    exact Finset.card_pos.mp (by omega)
  · obtain ⟨P, _, _, _, rfl⟩ := mem_scaleThreeShellSixFacet.mp hv
    exact Finset.insert_nonempty _ _

private theorem scaleThreeOrderedMarkAvoids_apex_iff {D : Set (Finset α)} {A : Finset α} (hA : A ∈ D)
    {F : Finset (scaleThreeFlagPrefix D A)}
    (hF : insert (scaleThreeFlagPrefixApex hA) F ∈ scaleThreeRipsComplex (scaleThreeFlagPrefix D A)) :
    scaleThreeOrderedMarkAvoids D ((insert (scaleThreeFlagPrefixApex hA) F).image Subtype.val) ↔
      scaleThreeShellAvoids A (F.image (fun v => v.val ∆ A)) := by
  let a := scaleThreeFlagPrefixApex hA
  constructor
  · intro ha T hT j hj hjT hsub
    let i : ShellMarkIndex A := ⟨⟨T, j⟩, Finset.mem_sigma.mpr ⟨hT, Finset.mem_filter.mpr ⟨hj, hjT⟩⟩⟩
    apply ha A hA i
    intro X hx
    obtain ⟨W, hw, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [show (∅ : Finset α) ∆ A = A from bot_symmDiff A]
      exact Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a F)
    · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hsub hw)
      have h' : v.val = W ∆ A := by simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ A) he
      exact Finset.mem_image.mpr ⟨v, Finset.mem_insert_of_mem hv, h'⟩
  · intro hs U hU i hmark
    have hEq := scaleThreeOrderedMarkedLabels_maximal i hF hmark
    have hAU := scaleThreeOrderedMarkedLabels_key_le i
      (hEq ▸ Finset.mem_image_of_mem Subtype.val (Finset.mem_insert_self a F) :
        A ∈ scaleThreeOrderedMarkedLabels U i)
    have hUA : scaleThreeFiltrationKey U ≤ scaleThreeFiltrationKey A := by
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (hmark (scaleThreeOrderedMarkedLabels_mem_self U i))
      exact he ▸ u.prop.2
    have hUeq : U = A := scaleThreeFiltrationKey_injective (le_antisymm hUA hAU)
    subst U
    obtain ⟨hT, hTcard, hj, hjT⟩ := scaleThreeShellMarkIndex_spec i
    apply hs i.val.1 (Finset.mem_powersetCard.mpr ⟨hT, hTcard⟩) i.val.2 hj hjT
    intro W hw
    have hWMark : W ∆ A ∈ scaleThreeOrderedMarkedLabels A i :=
      Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hw)
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hmark hWMark)
    have hvF : v ∈ F := (Finset.mem_insert.mp hv).resolve_left (fun h => by
      have hvA : v.val = A := congrArg Subtype.val h
      have hEq : (W ∆ A) ∆ A = (⊥ : Finset α) := by rw [← he, hvA, symmDiff_self]
      rw [symmDiff_symmDiff_cancel_right] at hEq
      exact (scaleThreeShellSevenFacet_ne_empty_vertex A i hw).ne_empty hEq)
    exact Finset.mem_image.mpr ⟨v, hvF, he ▸ symmDiff_symmDiff_cancel_right A W⟩

private def scaleThreeFlagPrefixMarkedLinkIso {D : Set (Finset α)} {A : Finset α} (hA : A ∈ D) :
    AbstractComplexIso (vertexLink (scaleThreeOrderMarkedPrefixComplex D (scaleThreeFlagPrefix D A))
      (scaleThreeFlagPrefixApex hA)) (scaleThreeFlagTranslatedMarkedLinkComplex D A) := by
  let a := scaleThreeFlagPrefixApex hA
  let E := scaleThreeFlagPrefix D A
  let K := scaleThreeRipsComplex E
  let K' := scaleThreeOrderMarkedPrefixComplex D E
  let e := scaleThreeFlagPrefixLinkIso hA
  let j : LinkVertex K' a ≃ LinkVertex K a :=
    ⟨fun v => ⟨v.val, v.prop.1, v.prop.2.1⟩,
      fun v => ⟨v.val, v.prop.1, v.prop.2,
        scaleThreeOrderedMarkAvoids_small (lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp))⟩,
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨j.trans e.toEquiv, fun F => ?_⟩
  let V := F.image (Subtype.val : LinkVertex K' a → E)
  have heF : (F.map (j.trans e.toEquiv).toEmbedding).image Subtype.val =
      V.image (fun v => v.val ∆ A) := by
    rw [Finset.map_eq_image, Finset.image_image]
    change _ = (F.image (Subtype.val : LinkVertex K' a → E)).image _
    rw [Finset.image_image]
    rfl
  have heA : F.map (j.trans e.toEquiv).toEmbedding ∈ scaleThreeRipsComplex (scaleThreeFlagTranslatedLink D A) ↔
      F.Nonempty ∧ insert a V ∈ K := by
    have h := e.map_face_iff (F.map j.toEmbedding)
    rw [Finset.map_map] at h
    change _ ↔ (F.map j.toEmbedding).Nonempty ∧
      insert a ((F.map j.toEmbedding).image (Subtype.val : LinkVertex K a → E)) ∈ K at h
    have hV : (F.map j.toEmbedding).image (Subtype.val : LinkVertex K a → E) = V := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rwa [hV, Finset.map_nonempty] at h
  change (_ ∈ scaleThreeRipsComplex (scaleThreeFlagTranslatedLink D A) ∧
    scaleThreeShellTrim A (F.map (j.trans e.toEquiv).toEmbedding)) ↔
      F.Nonempty ∧ insert a V ∈ K ∧ scaleThreeOrderedMarkAvoids D ((insert a V).image Subtype.val)
  rw [heA, ← and_assoc]
  refine and_congr_right (fun h => ?_)
  unfold scaleThreeShellTrim
  rw [heF]
  exact (scaleThreeOrderedMarkAvoids_apex_iff hA h.2).symm


private def scaleThreeFlagTranslatedMarkedLinkHomeomorph (D : Set (Finset α)) (A : Finset α) :
    geometricRealization (scaleThreeFlagTranslatedMarkedLinkComplex D A) ≃ₜ
      realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink A))
        (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) := by
  let V := scaleThreeTranslatedLink A
  let O : Set V := {v | v.val ∆ A ∈ D}
  let G := scaleThreeRipsGraph V
  let K := cliqueComplex G
  let L := cliqueComplex (G.induce O)
  let W := scaleThreeFlagTranslatedLink D A
  let f : W ≃ O :=
    ⟨fun v => ⟨⟨v.val, v.prop.1⟩, v.prop.2⟩,
      fun v => ⟨v.val.val, v.val.prop, v.prop⟩, fun _ => rfl, fun _ => rfl⟩
  let g : scaleThreeRipsGraph W ≃g G.induce O := by
    refine ⟨f, ?_⟩
    intro v w
    change ((f v).val ≠ (f w).val ∧ (v.val ∆ w.val).card ≤ 3) ↔
      (v ≠ w ∧ (v.val ∆ w.val).card ≤ 3)
    exact and_congr_left' (not_congr (Subtype.val_injective.eq_iff.trans f.injective.eq_iff))
  let C (F : Finset O) := scaleThreeShellTrim A (F.image Subtype.val)
  let U (F : Finset V) := ∀ v ∈ F, v.val ∆ A ∈ D
  let R (F : Finset V) := scaleThreeShellTrim A F
  let e1 : geometricRealization (scaleThreeFlagTranslatedMarkedLinkComplex D A) ≃ₜ
      realizationOnFaces (scaleThreeRipsComplex W) (scaleThreeShellTrim A) :=
    faceRestrictedComplexRealizationHomeomorph _ _ _ _
  let e2 := realizationOnFacesHomeomorphOfIso (cliqueComplexIsoOfGraphIso g) (scaleThreeShellTrim A) C
    (fun F => by
      unfold C scaleThreeShellTrim
      rw [Finset.image_image, Finset.image_image]
      rfl)
  have he : Set.range (inducedCliqueRealizationInclusion G O) =
      {x : geometricRealization K | U x.val.weights.support} := by
    ext x
    exact inducedCliqueRealizationInclusion_range_iff G O x
  let e3 := (inducedCliqueRealizationRangeHomeomorph G O).trans (Homeomorph.setCongr he)
  have hs (x : geometricRealization L) :
      (e3 x).val.val.weights.support = x.val.weights.support.image Subtype.val := by
    change (inducedCliqueRealizationInclusion G O x).val.weights.support = _
    unfold inducedCliqueRealizationInclusion
    apply realizationMap_support
  let e4 := e3.subtype (p := fun x => C x.val.weights.support)
    (q := fun x => R x.val.val.weights.support) (fun x => by rw [hs])
  let pack : {x : realizationOnFaces K U // R x.val.val.weights.support} ≃ₜ
      realizationOnFaces K (fun F => scaleThreeDownsetLinkFaces D A (F.image Subtype.val)) :=
    ⟨⟨fun x => ⟨x.val.val, x.prop, fun v hv => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
          exact x.val.prop w hw⟩,
        fun x => ⟨⟨x.val, fun v hv => x.prop.2 v.val (Finset.mem_image_of_mem _ hv)⟩, x.prop.1⟩,
        fun _ => rfl, fun _ => rfl⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  exact e1.trans (e2.trans (e4.trans pack))

private theorem scaleThreeFlagPrefixMarked_small_contractible {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) {A : Finset (Fin n)} (hA : A ∈ D) (hSmall : A.card ≤ 3) :
    ContractibleSpace (geometricRealization (scaleThreeOrderMarkedPrefixComplex D (scaleThreeFlagPrefix D A))) := by
  let E := scaleThreeFlagPrefix D A
  let K := scaleThreeRipsComplex E
  let K' := scaleThreeOrderMarkedPrefixComplex D E
  have hBound (v : E) : v.val.card ≤ 3 := (scaleThreeFiltrationKey_card_le v.prop.2).trans hSmall
  have hAll (x : geometricRealization K) : scaleThreeOrderedMarkAvoids D (x.val.weights.support.image Subtype.val) := by
    intro U hU i hSub
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (hSub (scaleThreeOrderedMarkedLabels_mem_self U i))
    have hcard := hBound u
    rw [he] at hcard
    have hc := Finset.card_le_card (scaleThreeShellMarkCore_subset i)
    rw [scaleThreeShellMarkCore_card] at hc
    omega
  have h0 : (∅ : Finset (Fin n)) ∈ scaleThreePrefix A := by
    rcases A.eq_empty_or_nonempty with rfl | hn
    · exact le_rfl (a := scaleThreeFiltrationKey (∅ : Finset (Fin n)))
    · have hlt : (∅ : Finset (Fin n)).card < A.card := Finset.card_pos.mpr hn
      exact (scaleThreeFiltrationKey_lt_of_card_lt hlt).le
  let o : E := ⟨∅, hD hA (Finset.empty_subset _), h0⟩
  let : ContractibleSpace (geometricRealization K) :=
    scaleThreeRips_contractible_of_center o (fun v => by
      change ((⊥ : Finset (Fin n)) ∆ v.val).card ≤ 3
      rw [bot_symmDiff]
      exact hBound v)
  let e : geometricRealization K' ≃ₜ geometricRealization K :=
    ⟨⟨fun x => ⟨x.val, x.prop.1⟩, fun x => ⟨x.val, x.prop, hAll x⟩, fun _ => rfl, fun _ => rfl⟩,
      continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  exact e.contractibleSpace

omit [Fintype α] in
private theorem scaleThreeFlagPrefix_eq_insert {D : Set (Finset α)} {A : Finset α} (hA : A ∈ D) :
    scaleThreeFlagPrefix D A = insert A (scaleThreeFlagEarlier D A) := by
  ext V
  change (V ∈ D ∧ V ∈ scaleThreePrefix A) ↔ V ∈ insert A (scaleThreeFlagEarlier D A)
  rw [scaleThreePrefix_eq_insert]
  simp only [Set.mem_insert_iff]
  constructor
  · rintro ⟨hV, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hV, h⟩
  · rintro (rfl | h)
    · exact ⟨hA, Or.inl rfl⟩
    · exact ⟨h.1, Or.inr h.2⟩

private theorem scaleThreeFlagEarlier_prefix_predecessor {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) {A : Finset (Fin n)} (hA : A ∈ D) (hAn : A.Nonempty) :
    ∃ B ∈ D, scaleThreeFlagEarlier D A = scaleThreeFlagPrefix D B := by
  let E := (scaleThreeFlagEarlier D A).toFinset
  have hE : E.Nonempty := by
    refine ⟨∅, Set.mem_toFinset.mpr ⟨hD hA (Finset.empty_subset _), ?_⟩⟩
    exact scaleThreeFiltrationKey_lt_of_card_lt (Finset.card_pos.mpr hAn)
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image E scaleThreeFiltrationKey hE
  have hb : B ∈ scaleThreeFlagEarlier D A := Set.mem_toFinset.mp hB
  refine ⟨B, hb.1, ?_⟩
  ext V
  exact ⟨fun h => ⟨h.1, hmax _ (Set.mem_toFinset.mpr h)⟩,
    fun h => ⟨h.1, (show scaleThreeFiltrationKey V ≤ scaleThreeFiltrationKey B from h.2).trans_lt
      (show scaleThreeFiltrationKey B < scaleThreeFiltrationKey A from hb.2)⟩⟩

private theorem scaleThreeDownsetPrefixMarked_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) (count : Finset (Fin n) → ℕ)
    (hSmallCount : ∀ {V}, V.card ≤ 3 → count V = 0)
    (hLink : ∀ {V}, V ∈ D → V.Nonempty →
      Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink V))
          (fun F => scaleThreeDownsetLinkFaces D V (F.image Subtype.val)) ≃ₕ SphereBouquet 3 (count V)))
    (A : Finset (Fin n)) (hA : A ∈ D) :
    Nonempty (geometricRealization (scaleThreeOrderMarkedPrefixComplex D (scaleThreeFlagPrefix D A)) ≃ₕ
      SphereBouquet 4 (∑ V ∈ (scaleThreeFlagPrefix D A).toFinset, count V)) := by
  induction A using (measure (fun A : Finset (Fin n) => (scaleThreeFlagPrefix D A).toFinset.card)).wf.induction with
  | h A ih =>
    by_cases hSmall : A.card ≤ 3
    · have hSum : (∑ V ∈ (scaleThreeFlagPrefix D A).toFinset,
          count V) = 0 := by
        apply Finset.sum_eq_zero
        intro V hV
        exact hSmallCount
          ((scaleThreeFiltrationKey_card_le (Set.mem_toFinset.mp hV).2).trans hSmall)
      rw [hSum]
      let := scaleThreeFlagPrefixMarked_small_contractible hD hA hSmall
      exact ContractibleSpace.hequiv_unit _
    · have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B, hB, hEq⟩ := scaleThreeFlagEarlier_prefix_predecessor hD hA hAn
      have hFamilies : (scaleThreeFlagPrefix D A).toFinset =
          insert A (scaleThreeFlagEarlier D A).toFinset := by
        ext V
        simp only [Set.mem_toFinset, scaleThreeFlagPrefix_eq_insert hA, Finset.mem_insert, Set.mem_insert_iff]
      have hNot : A ∉ (scaleThreeFlagEarlier D A).toFinset :=
        fun h => (lt_irrefl (scaleThreeFiltrationKey A)) (Set.mem_toFinset.mp h).2
      have hlt : (scaleThreeFlagPrefix D B).toFinset.card < (scaleThreeFlagPrefix D A).toFinset.card := by
        rw [← hEq, hFamilies, Finset.card_insert_of_notMem hNot]
        omega
      obtain ⟨eOld⟩ := ih B hlt hB
      rw [← hEq] at eOld
      obtain ⟨eTrim⟩ := hLink hA hAn
      let eLink := (realizationHomotopyEquivOfIso (scaleThreeFlagPrefixMarkedLinkIso hA)).trans
        ((scaleThreeFlagTranslatedMarkedLinkHomeomorph D A).toHomotopyEquiv.trans eTrim)
      let K := scaleThreeOrderMarkedPrefixComplex D (scaleThreeFlagPrefix D A)
      let v := scaleThreeFlagPrefixApex hA
      let b := ∑ V ∈ (scaleThreeFlagEarlier D A).toFinset, count V
      let c := count A
      let eX := (realizationHomotopyEquivOfIso (scaleThreeFlagPrefixMarkedDeletionIso hA)).trans eOld
      let f := vertexLinkInclusion K v
      have hf : f.Nullhomotopic := by
        apply nullhomotopic_of_models eLink eX _ f
        intro g
        obtain ⟨H⟩ := sphereBouquet_source_fixedNullhomotopy (g (sphereBouquetBasepoint 3 c))
          (fun f => sphereBouquet_target_fixedNullhomotopy_at 4 (sphere_fixedNullhomotopy_of_lt (by decide)) b
            f (g (sphereBouquetBasepoint 3 c))) c g rfl
        exact H.toNullhomotopic
      let eCone := mappingConeSphereBouquetModelEquiv f 3 b c eX eLink hf
      rw [hFamilies, Finset.sum_insert hNot, Nat.add_comm]
      exact ⟨(deletionLinkMappingConeHomeomorph K v).symm.toHomotopyEquiv.trans eCone⟩

/-- The fourth sphere count for a flag downset, summed over its vertex
filtration. -/
def scaleThreeFlagSphereCount (D : Set (Finset α)) : ℕ :=
  ∑ A ∈ D.toFinset, scaleThreeFlagTranslatedLinkSphereCount D A

private theorem scaleThreeOrderMarkedCubeComplement_bouquet_of_links {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) (hNonempty : D.Nonempty) (count : Finset (Fin n) → ℕ)
    (hSmallCount : ∀ {V}, V.card ≤ 3 → count V = 0)
    (hLink : ∀ {V}, V ∈ D → V.Nonempty →
      Nonempty (realizationOnFaces (scaleThreeRipsComplex (scaleThreeTranslatedLink V))
          (fun F => scaleThreeDownsetLinkFaces D V (F.image Subtype.val)) ≃ₕ SphereBouquet 3 (count V))) :
    Nonempty (scaleThreeOrderMarkedCubeComplement D ≃ₕ SphereBouquet 4 (∑ A ∈ D.toFinset, count A)) := by
  have hFin : D.toFinset.Nonempty := by
    obtain ⟨A, hA⟩ := hNonempty
    exact ⟨A, Set.mem_toFinset.mpr hA⟩
  obtain ⟨A, hA, hMax⟩ := Finset.exists_max_image D.toFinset scaleThreeFiltrationKey hFin
  have hEq : scaleThreeFlagPrefix D A = D := by
    ext V
    exact ⟨And.left, fun h => ⟨h, hMax _ (Set.mem_toFinset.mpr h)⟩⟩
  have h := scaleThreeDownsetPrefixMarked_bouquet hD count hSmallCount hLink A (Set.mem_toFinset.mp hA)
  rw [hEq] at h
  exact h


private theorem scaleThreeReplacementLinkCount_small {D : Set (Finset α)} [DecidablePred (· ∈ D)]
    {A : Finset α} (hSmall : A.card ≤ 3) : scaleThreeReplacementLinkCount D A = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∉ A ∧ (scaleThreeReplacementSingletons D A j).Nonempty
  · rw [scaleThreeReplacementLayerCount, ite_eq_left hj]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    simp only [scaleThreeReplacementTriples, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨i, hi⟩ := hj.2
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    have hiT : i ∉ T := fun h => (Finset.disjoint_left.mp hT.2.1) h hi
    have hCard := Finset.card_le_card (Finset.insert_subset hiA hT.1.1)
    rw [Finset.card_insert_of_notMem hiT, hT.1.2] at hCard
    omega
  · simp [scaleThreeReplacementLayerCount, hj]

/-- The order-selected marked complement of a nonempty downset is a bouquet
of four-spheres counted by its allowed replacement layers. -/
theorem scaleThreeOrderMarkedCubeComplement_downset_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (hD : DownClosed D) (hNonempty : D.Nonempty) :
    Nonempty (scaleThreeOrderMarkedCubeComplement D ≃ₕ SphereBouquet 4 (scaleThreeReplacementCount D)) := by
  have hFaces {inst : Fintype D} : @Set.toFinset _ D inst =
      (univ : Finset (Finset (Fin n))).filter (· ∈ D) := by
    ext A
    simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  let Model (faces : Finset (Finset (Fin n))) : Prop :=
    Nonempty (scaleThreeOrderMarkedCubeComplement D ≃ₕ
      SphereBouquet 4 (∑ A ∈ faces, scaleThreeReplacementLinkCount D A))
  change Model (univ.filter (· ∈ D))
  exact Eq.mp (congrArg Model hFaces)
    (scaleThreeOrderMarkedCubeComplement_bouquet_of_links hD hNonempty (scaleThreeReplacementLinkCount D)
      scaleThreeReplacementLinkCount_small (scaleThreeDownsetTranslatedLink_trim_bouquet hD))

private theorem scaleThreeFlagLinkSphereCount_small {D : Set (Finset α)} {A : Finset α}
    (hSmall : A.card ≤ 3) : scaleThreeFlagTranslatedLinkSphereCount D A = 0 := by
  unfold scaleThreeFlagTranslatedLinkSphereCount
  apply Finset.sum_eq_zero
  intro j hj
  simp [scaleThreeFlagLinkLayerSphereCount, scaleThreeLinkLayerSphereCount_eq_zero_of_card_le_three A j hSmall]

/-- For every nonempty flag downset, the order-selected marked complement
has the homotopy type of the counted bouquet of four-spheres. -/
theorem scaleThreeOrderMarkedCubeComplement_flag_bouquet {n : ℕ} {D : Set (Finset (Fin n))}
    (hD : DownClosed D) (hNonempty : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    Nonempty (scaleThreeOrderMarkedCubeComplement D ≃ₕ SphereBouquet 4 (scaleThreeFlagSphereCount D)) :=
  scaleThreeOrderMarkedCubeComplement_bouquet_of_links hD hNonempty (scaleThreeFlagTranslatedLinkSphereCount D)
    scaleThreeFlagLinkSphereCount_small (scaleThreeFlagTranslatedLink_trim_bouquet hD hflag)


private abbrev OrderMarkerIndex (D : Set (Finset α)) := Σ U : D, ShellMarkIndex U.val

private def scaleThreeOrderedFacet (D : Set (Finset α)) (i : OrderMarkerIndex D) : Finset D :=
  Finset.univ.filter (fun v => v.val ∈ scaleThreeOrderedMarkedLabels i.1.val i.2)

private theorem scaleThreeOrderedFacet_image {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) :
    (scaleThreeOrderedFacet D i).image Subtype.val = scaleThreeOrderedMarkedLabels i.1.val i.2 := by
  ext X
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2
  · intro hx
    let x : D := ⟨X, hD i.1.prop (scaleThreeOrderedMarkedLabels_subset i.2 hx)⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private theorem scaleThreeOrderedFacet_card {D : Set (Finset α)} (hD : DownClosed D) (i : OrderMarkerIndex D) :
    (scaleThreeOrderedFacet D i).card = 8 := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, scaleThreeOrderedFacet_image hD,
    scaleThreeOrderedMarkedLabels_card]

private theorem scaleThreeOrderedFacet_face {D : Set (Finset α)} (hD : DownClosed D) (i : OrderMarkerIndex D) :
    scaleThreeOrderedFacet D i ∈ scaleThreeRipsComplex D := by
  refine ⟨Finset.card_pos.mp (by rw [scaleThreeOrderedFacet_card hD]; decide), ?_⟩
  intro u hu v hv hne
  exact ⟨hne, scaleThreeOrderedMarkedLabels_diameter i.2
    ((Finset.mem_filter.mp hu).2) ((Finset.mem_filter.mp hv).2)⟩

private theorem scaleThreeOrderedFacet_avoid_iff {D : Set (Finset α)} (hD : DownClosed D) {F : Finset D} :
    scaleThreeOrderedMarkAvoids D (F.image Subtype.val) ↔
      ∀ i : OrderMarkerIndex D, ¬ scaleThreeOrderedFacet D i ⊆ F := by
  constructor
  · intro h i hi
    apply h i.1.val i.1.prop i.2
    rw [← scaleThreeOrderedFacet_image hD i]
    exact Finset.image_subset_image hi
  · intro h U hU i hi
    let k : OrderMarkerIndex D := ⟨⟨U, hU⟩, i⟩
    apply h k
    apply (Finset.image_subset_image_iff Subtype.val_injective).mp
    rw [scaleThreeOrderedFacet_image hD k]
    exact hi

private theorem scaleThreeOrderedFacet_maximal {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) {F : Finset D} (hF : F ∈ scaleThreeRipsComplex D) (hi : scaleThreeOrderedFacet D i ⊆ F) :
    F = scaleThreeOrderedFacet D i := by
  apply Finset.image_injective Subtype.val_injective
  rw [scaleThreeOrderedFacet_image hD i]
  apply scaleThreeOrderedMarkedLabels_maximal i.2 hF
  rw [← scaleThreeOrderedFacet_image hD i]
  exact Finset.image_subset_image hi

private theorem scaleThreeOrderedMarkedLabels_inCube {D : Set (Finset α)} (i k : OrderMarkerIndex D)
    (h : ∀ X ∈ scaleThreeOrderedMarkedLabels k.1.val k.2, X ∆ i.1.val ⊆ scaleThreeShellMarkCore i.2) :
    k = i := by
  let U := i.1.val
  let W := k.1.val
  let B := scaleThreeShellMarkCore i.2
  let C := scaleThreeShellMarkCore k.2
  have hw : W ∆ U ⊆ B := h _ (scaleThreeOrderedMarkedLabels_mem_self W k.2)
  have hCut (S : Finset α) (hS : S ∈ scaleThreeShellSevenFacet k.2.val.1 k.2.val.2) : S ⊆ B := by
    have hX : S ∆ W ∈ scaleThreeOrderedMarkedLabels W k.2 :=
      Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hS)
    have hSub : ((S ∆ W) ∆ U) ∆ (W ∆ U) ⊆ B :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset (h _ hX) hw)
    rwa [symmDiff_toggle_pair, symmDiff_symmDiff_cancel_right] at hSub
  have hCB : C ⊆ B := by
    have hT := hCut k.2.val.1 (Finset.mem_insert_self _ _)
    obtain ⟨S, hS⟩ := scaleThreeShellSixFacet_nonempty k.2.val.2 (scaleThreeShellMarkIndex_spec k.2).2.1
    have hSB := hCut S (Finset.mem_insert_of_mem hS)
    obtain ⟨P, _, _, _, he⟩ := mem_scaleThreeShellSixFacet.mp hS
    exact Finset.insert_subset (hSB (he.symm ▸ Finset.mem_insert_self _ _)) hT
  have hBC : C = B := Finset.eq_of_subset_of_card_le hCB (by
    change (scaleThreeShellMarkCore i.2).card ≤ (scaleThreeShellMarkCore k.2).card
    rw [scaleThreeShellMarkCore_card, scaleThreeShellMarkCore_card])
  have hU : B ⊆ U := scaleThreeShellMarkCore_subset i.2
  have hW : B ⊆ W := hBC ▸ scaleThreeShellMarkCore_subset k.2
  have hWU : W = U := by
    apply symmDiff_eq_bot.mp
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hB := hw hx
    rcases Finset.mem_symmDiff.mp hx with hx | hx
    · exact hx.2 (hU hB)
    · exact hx.2 (hW hB)
  obtain ⟨⟨U', hU'⟩, i'⟩ := i
  obtain ⟨⟨W', hW'⟩, k'⟩ := k
  change W' = U' at hWU
  subst W'
  have he : k' = i' := scaleThreeShellMarkCore_injective hBC
  subst k'
  rfl

private theorem scaleThreeOrderedFacet_injective {D : Set (Finset α)} (hD : DownClosed D) :
    Function.Injective (scaleThreeOrderedFacet D) := by
  intro k i he
  have hEq := congrArg (fun F : Finset D => F.image Subtype.val) he
  rw [scaleThreeOrderedFacet_image hD k, scaleThreeOrderedFacet_image hD i] at hEq
  apply scaleThreeOrderedMarkedLabels_inCube i k
  intro X hx
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp (hEq ▸ hx)
  rw [symmDiff_symmDiff_cancel_right]
  exact (Finset.mem_insert.mp hY).elim
    (fun h => h.symm ▸ Finset.empty_subset _)
    (scaleThreeShellSevenFacet_inside (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))

private def scaleThreeOrderedCubeAxis : Fin 8 ↪ Fin 8 × Bool :=
  ⟨fun i => (i, true), fun _ _ h => congrArg Prod.fst h⟩

private theorem scaleThreeOrderedCubeEmbedding_exists {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) :
    ∃ e : (Fin 8 × Bool) ↪ D,
      (∀ F, F ∈ cliqueComplex (crossPolytopeGraph 7) → F.image e ∈ scaleThreeRipsComplex D) ∧
      (∀ v, (e v).val ∆ i.1.val ⊆ scaleThreeShellMarkCore i.2) ∧
      ((Finset.univ : Finset (Fin 8)).map (scaleThreeOrderedCubeAxis.trans e) = scaleThreeOrderedFacet D i) := by
  let U := i.1.val
  let B := scaleThreeShellMarkCore i.2
  obtain ⟨hTA, hT, hjA, hj⟩ := scaleThreeShellMarkIndex_spec i.2
  have hjT : i.2.val.2 ∉ i.2.val.1 := fun h => (lt_irrefl _) (hj _ h)
  obtain ⟨a, k, hk, ha, hImage⟩ := scaleThreeShellMarker_hasCoordinates hT hjT
  have haB : (Finset.univ : Finset (Fin 4)).map a = B := ha
  have hSub (p : Finset (Fin 4)) : p.map a ⊆ U :=
    (Finset.map_subset_map.mpr (Finset.subset_univ p)).trans (haB.symm ▸ scaleThreeShellMarkCore_subset i.2)
  let v (p : Finset (Fin 4)) : D :=
    ⟨p.map a ∆ U, by rw [symmDiff_of_le (hSub p)]; exact hD i.1.prop Finset.sdiff_subset⟩
  have hv : Function.Injective v := fun p q h => by
    have h' : (p.map a ∆ U) ∆ U = (q.map a ∆ U) ∆ U :=
      congrArg (fun x : D => x.val ∆ U) h
    rw [symmDiff_symmDiff_cancel_right, symmDiff_symmDiff_cancel_right] at h'
    exact Finset.map_injective _ h'
  have hAdj (p q : Finset (Fin 4)) :
      (scaleThreeRipsGraph D).Adj (v p) (v q) ↔ fourCubeScaleThreeGraph.Adj p q := by
    change (v p ≠ v q ∧ (p.map a ∆ U ∆ (q.map a ∆ U)).card ≤ 3) ↔
      (p ≠ q ∧ (p ∆ q).card ≤ 3)
    have he : (p ∆ q).map a = p.map a ∆ q.map a := by
      rw [symmDiff, Finset.map_union, Finset.map_sdiff, Finset.map_sdiff, symmDiff]
    rw [symmDiff_toggle_pair, ← he, Finset.card_map, hv.ne_iff]
  let g := fourCubeScaleThreeGraphIso
  let M := scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase k) k
  let F : Finset (Fin 8 × Bool) := M.image g.symm
  have hFImage : F.image g = M := by
    rw [Finset.image_image]
    simp
  have hmcard : ∀ k : Fin 4,
      (scaleThreeShellMarker ((Finset.univ : Finset (Fin 4)).erase k) k).card = 8 := by decide +kernel
  have hFC : F.card = 8 := by
    change (M.image g.symm).card = 8
    rw [Finset.card_image_of_injective _ g.symm.injective]
    exact hmcard k
  have hF : F ∈ cliqueComplex (crossPolytopeGraph 7) := by
    refine ⟨Finset.card_pos.mp (by omega), fun x hx y hy hne => ?_⟩
    have hMem (z : Fin 8 × Bool) (hz : z ∈ F) : g z ∈ M :=
      hFImage ▸ Finset.mem_image_of_mem g hz
    exact g.map_adj_iff.mp ⟨g.injective.ne_iff.mpr hne,
      scaleThreeShellMarker_template_diameter k _ (hMem x hx) _ (hMem y hy)⟩
  obtain ⟨s, hs⟩ := crossPolytopeFacet_normalizingIso 7 hF hFC
  let t : crossPolytopeGraph 7 ≃g fourCubeScaleThreeGraph := s.trans g
  let e : (Fin 8 × Bool) ↪ D :=
    t.toEquiv.toEmbedding.trans ⟨v, hv⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro P hP
    refine ⟨hP.1.image _, ?_⟩
    intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact (hAdj _ _).mpr (t.map_adj_iff.mpr (hP.2 hp hq (fun h => hne (congrArg e h))))
  · intro p
    change ((t p).map a ∆ U) ∆ U ⊆ B
    rw [symmDiff_symmDiff_cancel_right, ← haB]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  · apply Finset.image_injective (f := Subtype.val) Subtype.val_injective
    rw [scaleThreeOrderedFacet_image hD i]
    rw [Finset.map_eq_image]
    have ht : (Finset.univ : Finset (Fin 8)).image (fun j => t (j, true)) = M :=
      calc
        _ = ((Finset.univ : Finset (Fin 8)).image (fun j => s (j, true))).image g :=
          Finset.image_image.symm
        _ = F.image g := congrArg (fun S : Finset (Fin 8 × Bool) => S.image g) hs
        _ = M := hFImage
    change ((Finset.univ : Finset (Fin 8)).image (fun j => v (t (j, true)))).image Subtype.val = _
    have hValues : Subtype.val ∘ v = fun p => coordinateFourCubeVertex ∅ a p ∆ U := by
      funext p
      change p.map a ∆ U = (∅ ∪ p.map a) ∆ U
      rw [Finset.empty_union]
    rw [Finset.image_image]
    change (Finset.univ : Finset (Fin 8)).image ((Subtype.val ∘ v) ∘ fun j => t (j, true)) = _
    rw [hValues, ← Finset.image_image, ht]
    change M.image ((fun P => P ∆ U) ∘ coordinateFourCubeVertex ∅ a) = _
    rw [← Finset.image_image, hImage]
    rfl


private def scaleThreeOrderedCubeEmbedding {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) : (Fin 8 × Bool) ↪ D :=
  (scaleThreeOrderedCubeEmbedding_exists hD i).choose

private def scaleThreeOrderedFacetEmbedding {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) : Fin 8 ↪ D :=
  scaleThreeOrderedCubeAxis.trans (scaleThreeOrderedCubeEmbedding hD i)

private theorem scaleThreeOrderedFacetEmbedding_image {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) :
    Finset.univ.map (scaleThreeOrderedFacetEmbedding hD i) = scaleThreeOrderedFacet D i :=
  (scaleThreeOrderedCubeEmbedding_exists hD i).choose_spec.2.2

private theorem scaleThreeOrderedFacetEmbedding_face {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) : Finset.univ.map (scaleThreeOrderedFacetEmbedding hD i) ∈ scaleThreeRipsComplex D := by
  rw [scaleThreeOrderedFacetEmbedding_image hD i]
  exact scaleThreeOrderedFacet_face hD i

private theorem scaleThreeOrderedFacetEmbedding_boundary {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) (F : Finset D) (hF : F ⊂ Finset.univ.map (scaleThreeOrderedFacetEmbedding hD i))
    (_ : F.Nonempty) : scaleThreeOrderedMarkAvoids D (F.image Subtype.val) := by
  have hc := Finset.card_lt_card hF
  rw [scaleThreeOrderedFacetEmbedding_image hD i, scaleThreeOrderedFacet_card hD i] at hc
  exact scaleThreeOrderedMarkAvoids_small hc

private theorem scaleThreeOrderedFacet_boundary_nullhomotopic {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) :
    (realizationFacetBoundaryInclusion (scaleThreeRipsComplex D)
      (fun F => scaleThreeOrderedMarkAvoids D (F.image Subtype.val)) (scaleThreeOrderedFacetEmbedding hD i)
      (scaleThreeOrderedFacetEmbedding_face hD i) (scaleThreeOrderedFacetEmbedding_boundary hD i)).Nullhomotopic := by
  let G := crossPolytopeGraph 7
  let F : Finset (Fin 8 × Bool) := Finset.univ.map scaleThreeOrderedCubeAxis
  let I := realizationOnFaces (cliqueComplex G) (fun S => ¬ F ⊆ S)
  let Y := realizationOnFaces (scaleThreeRipsComplex D) (fun F => scaleThreeOrderedMarkAvoids D (F.image Subtype.val))
  let f := scaleThreeOrderedCubeEmbedding hD i
  have hf := (scaleThreeOrderedCubeEmbedding_exists hD i).choose_spec
  let inclusion := realizationMap f hf.1
  have hOutside (x : I) : scaleThreeOrderedMarkAvoids D ((inclusion x.val).val.weights.support.image Subtype.val) := by
    apply (scaleThreeOrderedFacet_avoid_iff hD).mpr
    intro k h
    change scaleThreeOrderedFacet D k ⊆ (inclusion x.val).val.weights.support at h
    have hSupp := realizationMap_support f hf.1 x.val
    rw [hSupp] at h
    have hki : k = i := by
      apply scaleThreeOrderedMarkedLabels_inCube i k
      intro X hX
      rw [← scaleThreeOrderedFacet_image hD k] at hX
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (h hv)
      exact hf.2.1 w
    subst k
    have he : F.image f = scaleThreeOrderedFacet D i := by
      change (Finset.univ.map scaleThreeOrderedCubeAxis).image f = _
      have h := hf.2.2
      rw [Finset.map_eq_image] at h
      rw [Finset.map_eq_image, Finset.image_image]
      exact h
    exact x.prop ((Finset.image_subset_image_iff f.injective).mp (he.symm ▸ h))
  let inc : C(I, Y) := ⟨fun x => ⟨inclusion x.val, hOutside x⟩,
    (inclusion.continuous.comp continuous_subtype_val).subtype_mk hOutside⟩
  have hF : F ∈ cliqueComplex G := by
    apply (crossPolytope_face_iff 7 F).mpr
    refine ⟨Finset.univ_nonempty.map, ?_⟩
    rintro j ⟨_, hj⟩
    obtain ⟨k, _, he⟩ := Finset.mem_map.mp hj
    exact Bool.noConfusion (congrArg Prod.snd he)
  let b := realizationFacetBoundaryInclusion (cliqueComplex G) (fun S => ¬ F ⊆ S)
    scaleThreeOrderedCubeAxis hF (fun S h _ => h.not_ge)
  let : ContractibleSpace I := by
    change ContractibleSpace (realizationOnFaces (cliqueComplex (crossPolytopeGraph 7))
      (fun S => ¬ Finset.univ.map scaleThreeOrderedCubeAxis ⊆ S))
    rw [Finset.map_eq_image]
    exact crossPolytope_withoutPositiveFacet_contractible 7
  have he : inc.comp b = realizationFacetBoundaryInclusion (scaleThreeRipsComplex D)
      (fun F => scaleThreeOrderedMarkAvoids D (F.image Subtype.val)) (scaleThreeOrderedFacetEmbedding hD i)
      (scaleThreeOrderedFacetEmbedding_face hD i) (scaleThreeOrderedFacetEmbedding_boundary hD i) := by
    apply ContinuousMap.ext
    intro j
    apply Subtype.ext
    apply Subtype.ext
    change (j.val.map scaleThreeOrderedCubeAxis).map f = j.val.map (scaleThreeOrderedCubeAxis.trans f)
    rw [StdSimplex.map_map]
    rfl
  rw [← he]
  exact ((id_nullhomotopic I).comp_left b).comp_right inc

private theorem scaleThreeOrderMarkerIndex_card (D : Set (Finset α)) :
    Fintype.card (OrderMarkerIndex D) = ∑ U ∈ D.toFinset, U.card.choose 4 := by
  classical
  rw [Fintype.card_sigma]
  have hc (U : D) : Fintype.card (ShellMarkIndex U.val) = U.val.card.choose 4 := by
    rw [Fintype.card_coe, scaleThreeShellMarkedIndices, Finset.card_sigma, ← scaleThreeShellTripleSphereCount_sum U.val]
    apply Finset.sum_congr rfl
    intro T _
    rfl
  simp_rw [hc]
  let e : D ≃ ↑D.toFinset :=
    ⟨fun U => ⟨U.val, Set.mem_toFinset.mpr U.prop⟩,
      fun U => ⟨U.val, Set.mem_toFinset.mp U.prop⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.sum_equiv e (fun U : D => U.val.card.choose 4)
    (fun U => U.val.card.choose 4) (fun _ => rfl)).trans
      (Finset.sum_coe_sort D.toFinset (fun U : Finset α => U.card.choose 4))

private theorem scaleThreeOrderMarkedCubeComplement_to_wedge {D : Set (Finset α)}
    (hD : DownClosed D) {b : ℕ} (eB : scaleThreeOrderMarkedCubeComplement D ≃ₕ SphereBouquet 4 b) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 4 b)
        (sphereBouquetBasepoint 7 (∑ A ∈ D.toFinset, A.card.choose 4))) := by
  let K := scaleThreeRipsComplex D
  let P (F : Finset D) := scaleThreeOrderedMarkAvoids D (F.image Subtype.val)
  let X := realizationOnFaces K P
  let n := Fintype.card (OrderMarkerIndex D)
  have hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T :=
    fun {_ _} _ hp ht _ => scaleThreeOrderedMarkAvoids_mono hp (Finset.image_subset_image ht)
  let eBase : X ≃ₕ SphereBouquet 4 b :=
    ((faceRestrictedComplexRealizationHomeomorph K P hP
      (fun _ => scaleThreeOrderedMarkAvoids_small (by simp))).symm.toHomotopyEquiv).trans eB
  let q := sphereBouquetBasepoint 4 b
  let p := eBase.invFun q
  let : PathConnectedSpace (SphereBouquet 4 b) := sphereBouquet_pathConnectedSpace _ (by decide) _
  let : PathConnectedSpace X :=
    ⟨⟨p⟩, fun x y =>
      (Joined.symm ⟨eBase.left_inv.some.evalAt x⟩).trans
        (((PathConnectedSpace.joined (eBase x) (eBase y)).map eBase.invFun.continuous).trans
          ⟨eBase.left_inv.some.evalAt y⟩)⟩
  obtain ⟨eSplit⟩ := realizationFacetFamilyAttachmentSplit K P hP p 6
    (Finset.univ : Finset (OrderMarkerIndex D)) (scaleThreeOrderedFacetEmbedding hD)
    (scaleThreeOrderedFacetEmbedding_face hD) (scaleThreeOrderedFacetEmbedding_boundary hD)
    (fun i _ h => (scaleThreeOrderedFacet_avoid_iff hD).mp h i (by rw [scaleThreeOrderedFacetEmbedding_image]))
    (fun i _ j _ h => by
      apply scaleThreeOrderedFacet_injective hD
      exact (scaleThreeOrderedFacetEmbedding_image hD i).symm.trans
        (h.trans (scaleThreeOrderedFacetEmbedding_image hD j)))
    (fun i _ => scaleThreeOrderedFacet_boundary_nullhomotopic hD i)
  have hAll (x : geometricRealization K) : P x.val.weights.support ∨
      ∃ i ∈ (Finset.univ : Finset (OrderMarkerIndex D)),
        x.val.weights.support ⊆ Finset.univ.map (scaleThreeOrderedFacetEmbedding hD i) := by
    by_cases h : P x.val.weights.support
    · exact Or.inl h
    · have hnot : ¬ ∀ i : OrderMarkerIndex D, ¬ scaleThreeOrderedFacet D i ⊆ x.val.weights.support :=
        fun hp => h ((scaleThreeOrderedFacet_avoid_iff hD).mpr hp)
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      exact Or.inr ⟨i, Finset.mem_univ _,
        ((scaleThreeOrderedFacet_maximal hD i x.prop (not_not.mp hi)).trans
          (scaleThreeOrderedFacetEmbedding_image hD i).symm).le⟩
  let e : geometricRealization K ≃ₜ realizationOnFaces K
      (fun F => P F ∨ ∃ i ∈ (Finset.univ : Finset (OrderMarkerIndex D)),
        F ⊆ Finset.univ.map (scaleThreeOrderedFacetEmbedding hD i)) :=
    ⟨⟨fun x => ⟨x, hAll x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
      continuous_id.subtype_mk _, continuous_subtype_val⟩
  rw [Finset.card_univ] at eSplit
  let right := sphereBouquetSuspensionBasedHomotopyEquiv 6 n
  let es1 := (basedWedgeHomotopyEquiv (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl p))
    right.symm).toHomotopyEquiv
  let es2 := pointedWedgeSuspensionOldTargetEquiv (A := SphereBouquet 6 n) p q eBase
    (eBase.right_inv.some.evalAt q)
  let es3 := (basedWedgeHomotopyEquiv (BasedHomotopyEquiv.ofHomeomorph (BasedHomeomorph.refl q))
    right).toHomotopyEquiv
  rw [← scaleThreeOrderMarkerIndex_card D]
  exact ⟨e.toHomotopyEquiv.trans (eSplit.trans (es1.trans (es2.trans es3)))⟩

/-- At scale three, a nonempty downset has the counted four-sphere bouquet
together with one seven-sphere per coordinate four-cube. -/
theorem scaleThreeRips_downset_mixedWedge {n : ℕ} {D : Set (Finset (Fin n))}
    [DecidablePred (· ∈ D)] (hD : DownClosed D) (hNonempty : D.Nonempty) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 4 (scaleThreeReplacementCount D))
        (sphereBouquetBasepoint 7 (coordinateCubes D 4).card)) := by
  rw [coordinateCubes_card hD]
  exact (scaleThreeOrderMarkedCubeComplement_downset_bouquet hD hNonempty).elim
    (scaleThreeOrderMarkedCubeComplement_to_wedge hD)

/-- The scale-three realization of a nonempty flag downset is a bouquet
of its counted four-spheres and one seven-sphere per coordinate four-cube. -/
theorem scaleThreeRips_flag_mixedWedge {n : ℕ} {D : Set (Finset (Fin n))} (hD : DownClosed D)
    (hNonempty : D.Nonempty) (hflag : MinimalNonfaceSizeBound D 2) :
    Nonempty (geometricRealization (scaleThreeRipsComplex D) ≃ₕ
      PointedWedge (sphereBouquetBasepoint 4 (scaleThreeFlagSphereCount D))
        (sphereBouquetBasepoint 7 (∑ A ∈ D.toFinset, A.card.choose 4))) :=
  (scaleThreeOrderMarkedCubeComplement_flag_bouquet hD hNonempty hflag).elim
    (scaleThreeOrderMarkedCubeComplement_to_wedge hD)

section CubeMarking

variable {β : Type*} [DecidableEq β] [Fintype β]

/-- A choice of maximal seven-simplex for each contained coordinate
four-cube. The simplex belongs to that cube alone among the contained
four-cubes. -/
structure ScaleThreeCubeMarking (D : Set (Finset β)) where
  facet : ↥(coordinateCubes D 4) → Finset D
  face : ∀ c, facet c ∈ scaleThreeRipsComplex D
  card : ∀ c, (facet c).card = 8
  maximal : ∀ c ⦃F⦄, F ∈ scaleThreeRipsComplex D → facet c ⊆ F → F = facet c
  contained : ∀ c, ((facet c).image Subtype.val : Set (Finset β)) ⊆ coordinateCubeVertices c.val.1 c.val.2
  separates : ∀ i c, ((facet i).image Subtype.val : Set (Finset β)) ⊆
    coordinateCubeVertices c.val.1 c.val.2 → i = c

/-- The subspace left after removing the interiors of the marked facets. -/
abbrev ScaleThreeCubeMarking.Complement {D : Set (Finset β)} (M : ScaleThreeCubeMarking D) :=
  realizationOnFaces (scaleThreeRipsComplex D) (fun F => ∀ c, ¬ M.facet c ⊆ F)

omit [Fintype β] in
private theorem mem_coordinateCubeVertices_iff_symmDiff_subset {U B V : Finset β} (hB : B ⊆ U) :
    V ∈ coordinateCubeVertices U B ↔ V ∆ U ⊆ B := by
  change (U \ B ⊆ V ∧ V ⊆ U) ↔ V ∆ U ⊆ B
  constructor
  · intro h x hx
    rcases Finset.mem_symmDiff.mp hx with hx | hx
    · exact (hx.2 (h.2 hx.1)).elim
    · by_contra hn
      exact hx.2 (h.1 (Finset.mem_sdiff.mpr ⟨hx.1, hn⟩))
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxU, hxB⟩ := Finset.mem_sdiff.mp hx
      by_contra hn
      exact hxB (h (Finset.mem_symmDiff.mpr (Or.inr ⟨hxU, hn⟩)))
    · intro x hx
      by_contra hn
      exact hn (hB (h (Finset.mem_symmDiff.mpr (Or.inl ⟨hx, hn⟩))))

private def scaleThreeOrderMarkerCube {D : Set (Finset α)} (hD : DownClosed D)
    (i : OrderMarkerIndex D) : ↥(coordinateCubes D 4) :=
  ⟨⟨i.1.val, scaleThreeShellMarkCore i.2⟩, mem_coordinateCubes.mpr
    ⟨scaleThreeShellMarkCore_subset i.2, scaleThreeShellMarkCore_card i.2,
      (coordinateCubeVertices_subset_iff hD _ _).mpr i.1.prop⟩⟩

private def scaleThreeOrderMarkerCubeEquiv {D : Set (Finset α)} (hD : DownClosed D) :
    OrderMarkerIndex D ≃ ↥(coordinateCubes D 4) := by
  let f := scaleThreeOrderMarkerCube hD
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨?_, ?_⟩
  · rintro ⟨U, i⟩ ⟨V, j⟩ h
    have hu : U = V := Subtype.ext (congrArg (fun c : ↥(coordinateCubes D 4) => c.val.1) h)
    subst V
    have hij := scaleThreeShellMarkCore_injective
      (congrArg (fun c : ↥(coordinateCubes D 4) => c.val.2) h :
        scaleThreeShellMarkCore i = scaleThreeShellMarkCore j)
    exact congrArg (Sigma.mk U) hij
  · rw [scaleThreeOrderMarkerIndex_card D, Fintype.card_coe, coordinateCubes_card hD]

/-- The marking chosen by the vertex filtration. -/
def scaleThreeOrderCubeMarking {D : Set (Finset α)} (hD : DownClosed D) : ScaleThreeCubeMarking D := by
  let e := scaleThreeOrderMarkerCubeEquiv hD
  let M (c : ↥(coordinateCubes D 4)) := scaleThreeOrderedFacet D (e.symm c)
  have he (i : OrderMarkerIndex D) :
      (e i).val = ⟨i.1.val, scaleThreeShellMarkCore i.2⟩ := rfl
  refine ⟨M, fun c => scaleThreeOrderedFacet_face hD (e.symm c),
    fun c => scaleThreeOrderedFacet_card hD (e.symm c),
    fun c {_} => scaleThreeOrderedFacet_maximal hD (e.symm c), ?_, ?_⟩
  · intro c
    obtain ⟨i, rfl⟩ := e.surjective c
    simp only [M, e.symm_apply_apply, scaleThreeOrderedFacet_image hD, he]
    intro X hX
    apply (mem_coordinateCubeVertices_iff_symmDiff_subset (scaleThreeShellMarkCore_subset i.2)).mpr
    change X ∈ scaleThreeOrderedMarkedLabels i.1.val i.2 at hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    rw [symmDiff_symmDiff_cancel_right]
    exact (Finset.mem_insert.mp hY).elim
      (fun h => h.symm ▸ Finset.empty_subset _)
      (scaleThreeShellSevenFacet_inside (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  · intro c d
    obtain ⟨i, rfl⟩ := e.surjective c
    obtain ⟨j, rfl⟩ := e.surjective d
    simp only [M, e.symm_apply_apply, scaleThreeOrderedFacet_image hD, he]
    intro h
    apply congrArg e
    apply scaleThreeOrderedMarkedLabels_inCube j i
    intro X hX
    exact (mem_coordinateCubeVertices_iff_symmDiff_subset (scaleThreeShellMarkCore_subset j.2)).mp (h hX)

/-- The filtration's vertex-restricted complex realizes the complement
of the ordered marking. -/
def scaleThreeOrderCubeMarking_complementHomeomorph {D : Set (Finset α)} (hD : DownClosed D) :
    scaleThreeOrderMarkedCubeComplement D ≃ₜ (scaleThreeOrderCubeMarking hD).Complement := by
  let K := scaleThreeRipsComplex D
  let P (F : Finset D) := scaleThreeOrderedMarkAvoids D (F.image Subtype.val)
  have hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T :=
    fun {_ _} _ hp ht _ => scaleThreeOrderedMarkAvoids_mono hp (Finset.image_subset_image ht)
  let e := scaleThreeOrderMarkerCubeEquiv hD
  have he (F : Finset D) : P F ↔ ∀ c, ¬ (scaleThreeOrderCubeMarking hD).facet c ⊆ F := by
    refine (scaleThreeOrderedFacet_avoid_iff hD).trans ?_
    constructor
    · exact fun h c => h (e.symm c)
    · intro h i
      have hi := h (e i)
      change ¬ scaleThreeOrderedFacet D (e.symm (e i)) ⊆ F at hi
      rwa [e.symm_apply_apply] at hi
  have hSet : Set.ofPred (fun x : geometricRealization K => P x.val.weights.support) =
      Set.ofPred (fun x : geometricRealization K => ∀ c, ¬ (scaleThreeOrderCubeMarking hD).facet c ⊆
        x.val.weights.support) := by
    ext x
    exact he x.val.weights.support
  exact (faceRestrictedComplexRealizationHomeomorph K P hP
    (fun _ => scaleThreeOrderedMarkAvoids_small (by simp))).trans
      (Homeomorph.setCongr hSet)

end CubeMarking

end
end DaisyRips
