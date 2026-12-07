/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GroundFixedRankBounds
import DaisyRips.Topology.DownsetHomotopyClassification
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

open Finset Set ContinuousMap
open scoped Matroid

namespace DaisyRips

/-- The ternary matrices for the counterexample to Tutte determination. -/
def matroidTutteCounterexampleMatrix (second : Bool) : Matrix (Fin 4) (Fin 8) (ZMod 3) :=
  if second then
    !![1, 1, 1, 0, 1, 0, 0, 1;
       1, 1, 2, 0, 0, 1, 0, 1;
       1, 0, 1, 0, 0, 2, 1, 2;
       2, 2, 1, 1, 1, 1, 0, 0]
  else
    !![0, 1, 1, 0, 0, 1, 1, 1;
       0, 2, 0, 0, 1, 1, 0, 1;
       1, 1, 0, 1, 1, 2, 1, 0;
       2, 1, 0, 1, 2, 0, 1, 0]

/-- Select four columns in increasing ground-set order. -/
def matroidTutteCounterexampleColumns (second : Bool) (S : Finset (Fin 8)) :
    Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  let columns := (List.finRange 8).filter (fun k => decide (k ∈ S))
  fun i j => matroidTutteCounterexampleMatrix second i columns[j.val]!

private def detThree (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) : ZMod 3 :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

private def detFour (A : Matrix (Fin 4) (Fin 4) (ZMod 3)) : ZMod 3 :=
  ∑ j : Fin 4, (-1) ^ j.val * A 0 j * detThree (A.submatrix Fin.succ j.succAbove)

private theorem detFour_eq (A : Matrix (Fin 4) (Fin 4) (ZMod 3)) : detFour A = A.det := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.det_fin_three]
  unfold detThree
  ring

-- The table is verified against the actual four-column minors below.
private def exampleBases : Bool → Finset (Finset (Fin 8))
  | false => {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 2, 7},
  {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 3, 7}, {0, 1, 4, 7},
  {0, 1, 5, 7}, {0, 1, 6, 7}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 7},
  {0, 2, 4, 5}, {0, 2, 4, 6}, {0, 2, 5, 6}, {0, 2, 5, 7}, {0, 2, 6, 7},
  {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 4, 7}, {0, 3, 5, 6}, {0, 3, 6, 7},
  {0, 4, 5, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 2, 3, 4}, {1, 2, 3, 5},
  {1, 2, 4, 5}, {1, 2, 4, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 2, 5, 7},
  {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 4, 7}, {1, 3, 5, 6}, {1, 3, 5, 7},
  {1, 4, 5, 7}, {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 4, 7}, {2, 3, 5, 7},
  {2, 4, 5, 7}, {2, 4, 6, 7}, {2, 5, 6, 7}, {3, 4, 5, 7}, {3, 4, 6, 7},
  {3, 5, 6, 7}}
  | true => {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 7}, {0, 1, 3, 4},
  {0, 1, 3, 5}, {0, 1, 4, 7}, {0, 1, 5, 7}, {0, 2, 3, 4}, {0, 2, 3, 5},
  {0, 2, 3, 6}, {0, 2, 3, 7}, {0, 2, 4, 5}, {0, 2, 4, 6}, {0, 2, 4, 7},
  {0, 2, 5, 6}, {0, 2, 6, 7}, {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 4, 7},
  {0, 3, 5, 6}, {0, 3, 5, 7}, {0, 4, 5, 7}, {0, 4, 6, 7}, {0, 5, 6, 7},
  {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 3, 7}, {1, 2, 4, 5},
  {1, 2, 4, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 2, 6, 7}, {1, 3, 4, 5},
  {1, 3, 4, 6}, {1, 3, 4, 7}, {1, 3, 5, 6}, {1, 3, 5, 7}, {1, 4, 5, 7},
  {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 3, 6, 7},
  {2, 4, 5, 6}, {2, 4, 6, 7}, {3, 4, 5, 6}, {3, 4, 6, 7}, {3, 5, 6, 7},
  {4, 5, 6, 7}}

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem exampleBases_eq_minors (second : Bool) :
    exampleBases second = ((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
      (fun S => detFour (matroidTutteCounterexampleColumns second S) ≠ 0) := by
  cases second <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem exampleBases_exchange (second : Bool) :
    ∀ X ∈ exampleBases second, ∀ Y ∈ exampleBases second, ∀ a ∈ X \ Y,
      ∃ b ∈ Y \ X, insert b (X.erase a) ∈ exampleBases second := by
  cases second <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem exampleBases_nonempty (second : Bool) : (exampleBases second).Nonempty := by
  refine ⟨{0, 1, 2, 3}, ?_⟩
  cases second <;> decide

private noncomputable def exampleFinset (S : Set (Fin 8)) : Finset (Fin 8) :=
  S.toFinite.toFinset

@[simp] private theorem coe_exampleFinset (S : Set (Fin 8)) : (exampleFinset S : Set (Fin 8)) = S :=
  Set.Finite.coe_toFinset _

@[simp] private theorem exampleFinset_coe (S : Finset (Fin 8)) :
    exampleFinset (S : Set (Fin 8)) = S :=
  Finset.coe_injective (coe_exampleFinset _)

@[simp] private theorem mem_exampleFinset (S : Set (Fin 8)) (a : Fin 8) :
    a ∈ exampleFinset S ↔ a ∈ S :=
  Set.Finite.mem_toFinset _

/-- The column matroids of the two ternary matrices. The basis lists are
checked by determinants and satisfy the actual finite basis axioms. -/
noncomputable def matroidTutteCounterexample (second : Bool) : Matroid (Fin 8) :=
  Matroid.ofIsBaseOfFinite Set.finite_univ (fun S => exampleFinset S ∈ exampleBases second)
    (by
      obtain ⟨B, hB⟩ := exampleBases_nonempty second
      exact ⟨B, by simpa only [exampleFinset_coe] using hB⟩)
    (by
      intro X Y hX hY a ha
      obtain ⟨b, hb, hB⟩ := exampleBases_exchange second (exampleFinset X) hX (exampleFinset Y) hY a
        (by simpa using ha)
      refine ⟨b, by simpa using hb, ?_⟩
      have hEq : exampleFinset (insert b (X \ {a})) = insert b ((exampleFinset X).erase a) := by
        apply Finset.coe_injective
        simp
      change exampleFinset (insert b (X \ {a})) ∈ exampleBases second
      rwa [hEq])
    (fun _ _ => Set.subset_univ _)

private theorem example_isBase (second : Bool) (S : Set (Fin 8)) :
    (matroidTutteCounterexample second).IsBase S ↔ exampleFinset S ∈ exampleBases second :=
  Iff.rfl

private theorem example_ground (second : Bool) :
    (matroidTutteCounterexample second).E = Set.univ := rfl

theorem matroidTutteCounterexample_isBase_iff (second : Bool) (S : Finset (Fin 8)) :
    (matroidTutteCounterexample second).IsBase (S : Set (Fin 8)) ↔
      S.card = 4 ∧ (matroidTutteCounterexampleColumns second S).det ≠ 0 := by
  rw [example_isBase, exampleFinset_coe, exampleBases_eq_minors, Finset.mem_filter, Finset.mem_powersetCard,
    detFour_eq]
  simp

private def exampleIndep (second : Bool) (S : Finset (Fin 8)) : Prop :=
  ∃ B ∈ exampleBases second, S ⊆ B

private instance (second : Bool) (S : Finset (Fin 8)) : Decidable (exampleIndep second S) :=
  inferInstanceAs (Decidable (∃ B ∈ exampleBases second, S ⊆ B))

private theorem exampleIndep_iff (second : Bool) (S : Finset (Fin 8)) :
    (matroidTutteCounterexample second).Indep (S : Set (Fin 8)) ↔ exampleIndep second S := by
  classical
  rw [Matroid.indep_iff]
  constructor
  · rintro ⟨B, hB, hSB⟩
    refine ⟨exampleFinset B, (example_isBase second B).mp hB, Finset.coe_subset.mp ?_⟩
    rw [coe_exampleFinset]
    exact hSB
  · rintro ⟨B, hB, hSB⟩
    exact ⟨B, (example_isBase second B).mpr (by simpa using hB), Finset.coe_subset.mpr hSB⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem example_smallSets (second : Bool) :
    ∀ S ∈ (Finset.univ : Finset (Fin 8)).powerset, S.card ≤ 2 → exampleIndep second S := by
  cases second <;> decide +kernel

/-- Every pair of distinct columns is independent, so both examples are simple. -/
theorem matroidTutteCounterexample_smallSetsIndependent (second : Bool)
    (S : Finset (Fin 8)) (hS : S.card ≤ 2) :
    (matroidTutteCounterexample second).Indep (S : Set (Fin 8)) :=
  (exampleIndep_iff second S).mpr (example_smallSets second S (by simp) hS)

theorem matroidTutteCounterexample_rank (second : Bool) :
    (matroidTutteCounterexample second).eRank.toNat = 4 := by
  classical
  obtain ⟨B, hB⟩ := exampleBases_nonempty second
  have hbase : (matroidTutteCounterexample second).IsBase (B : Set (Fin 8)) := by
    apply (example_isBase second B).mpr
    simpa only [exampleFinset_coe] using hB
  have hcard := ((matroidTutteCounterexample_isBase_iff second B).mp hbase).1
  simpa [Set.encard_eq_coe_toFinset_card, hcard] using
    (congrArg ENat.toNat hbase.encard_eq_eRank).symm

private theorem exampleColumnBase_iff (second : Bool) (B : Finset (Fin 8)) (hcard : B.card = 4) :
    (matroidTutteCounterexample second).IsBase (B : Set (Fin 8)) ↔
      LinearIndepOn (ZMod 3) (matroidTutteCounterexampleMatrix second).col (B : Set (Fin 8)) := by
  classical
  let L := (List.finRange 8).filter (fun k => decide (k ∈ B))
  have hB : L.toFinset = B := by ext j; simp [L]
  have hnd : L.Nodup := (List.nodup_finRange _).filter _
  have hlen : L.length = 4 :=
    (List.toFinset_card_of_nodup hnd).symm.trans (congrArg Finset.card hB) |>.trans hcard
  let f (i : Fin 4) : (B : Set (Fin 8)) :=
    ⟨L.get (Fin.cast hlen.symm i), hB ▸ List.mem_toFinset.mpr (List.get_mem _ _)⟩
  let e : Fin 4 ≃ (B : Set (Fin 8)) := Equiv.ofBijective f (by
    constructor
    · intro i j h
      have h' := (List.nodup_iff_injective_get.mp hnd) (congrArg Subtype.val h)
      exact Fin.cast_injective _ h'
    · intro j
      have hj : j.val ∈ L := List.mem_toFinset.mp (hB.symm ▸ j.prop)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hj
      exact ⟨Fin.cast hlen i, Subtype.ext (by simpa [f] using hi)⟩)
  have he : (matroidTutteCounterexampleColumns second B).col =
      (fun j : (B : Set (Fin 8)) => (matroidTutteCounterexampleMatrix second).col j.val) ∘ e := by
    funext j i
    change matroidTutteCounterexampleMatrix second i L[j.val]! =
      matroidTutteCounterexampleMatrix second i (L.get (Fin.cast hlen.symm j))
    rw [getElem!_pos L j.val (hlen.symm ▸ j.isLt)]
    rfl
  change _ ↔ LinearIndependent (ZMod 3) (fun j : (B : Set (Fin 8)) =>
    (matroidTutteCounterexampleMatrix second).col j.val)
  rw [← linearIndependent_equiv e, ← he, Matrix.linearIndependent_col_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    matroidTutteCounterexample_isBase_iff, and_iff_right hcard]

/-- These are the column matroids of the displayed matrices over the field of three elements. -/
theorem matroidTutteCounterexample_indep_iff_linearIndepOn (second : Bool) (S : Set (Fin 8)) :
    (matroidTutteCounterexample second).Indep S ↔
      LinearIndepOn (ZMod 3) (matroidTutteCounterexampleMatrix second).col S := by
  classical
  let M := matroidTutteCounterexample second
  let v := (matroidTutteCounterexampleMatrix second).col
  change M.Indep S ↔ LinearIndepOn (ZMod 3) v S
  have hb (B : Set (Fin 8)) (hcard : B.ncard = 4) :
      M.IsBase B ↔ LinearIndepOn (ZMod 3) v B := by
    simpa only [Set.coe_toFinset] using exampleColumnBase_iff second B.toFinset
      (by rwa [← Set.ncard_eq_toFinset_card'])
  constructor
  · intro h
    obtain ⟨B, hB, hSB⟩ := h.exists_isBase_superset
    have hc : B.ncard = 4 := by
      change B.encard.toNat = 4
      rw [hB.encard_eq_eRank, matroidTutteCounterexample_rank]
    exact ((hb B hc).mp hB).mono hSB
  · intro h
    obtain ⟨B, hB⟩ := exampleBases_nonempty second
    have hbase : M.IsBase (B : Set (Fin 8)) := (example_isBase second _).mpr (by simpa using hB)
    have hcard := ((matroidTutteCounterexample_isBase_iff second B).mp hbase).1
    have hBlin := (exampleColumnBase_iff second B hcard).mp hbase
    have hRange (T : Set (Fin 8)) : Set.range (fun x : T => v x.val) = v '' T := by
      ext w
      simp
    have hBspan : Submodule.span (ZMod 3) (v '' (B : Set (Fin 8))) = ⊤ := by
      rw [← hRange]
      apply LinearIndependent.span_eq_top_of_card_eq_finrank' hBlin
      simp [hcard]
    have hspan : Submodule.span (ZMod 3) (v '' (Set.univ : Set (Fin 8))) = ⊤ :=
      top_unique (hBspan ▸ Submodule.span_mono (Set.image_mono (Set.subset_univ _)))
    let T := h.extend (Set.subset_univ S)
    have hT : LinearIndepOn (ZMod 3) v T := h.linearIndepOn_extend (Set.subset_univ S)
    have hTspan : Submodule.span (ZMod 3) (v '' T) = ⊤ :=
      (h.span_image_extend_eq_span_image (Set.subset_univ S)).trans hspan
    have hc := finrank_span_eq_card hT
    rw [hRange, hTspan, finrank_top] at hc
    have hTcard : T.ncard = 4 := by simpa [Set.ncard_eq_toFinset_card'] using hc.symm
    exact ((hb T hTcard).mpr hT).indep.subset (h.subset_extend (Set.subset_univ S))

private def exampleRankOn (second : Bool) (S : Finset (Fin 8)) : ℕ :=
  (exampleBases second).sup fun B => (B ∩ S).card

private theorem exampleRankOn_eq (second : Bool) (S : Finset (Fin 8)) :
    matroidFinsetRank (matroidTutteCounterexample second) S = exampleRankOn second S := by
  classical
  let M := matroidTutteCounterexample second
  change matroidFinsetRank M S = _
  obtain ⟨I, hI⟩ := M.exists_isBasis (S : Set (Fin 8)) (by rw [example_ground]; exact Set.subset_univ _)
  have hr : I.toFinset.card = matroidFinsetRank M S := by
    simpa [matroidFinsetRank, Set.encard_eq_coe_toFinset_card] using
      congrArg ENat.toNat hI.encard_eq_eRk
  obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
  apply le_antisymm
  · rw [← hr]
    have hsub : I.toFinset ⊆ exampleFinset B ∩ S := by simpa using Set.subset_inter hIB hI.subset
    exact Finset.le_sup_of_le ((example_isBase second B).mp hB) (Finset.card_le_card hsub)
  · apply Finset.sup_le
    intro J hJ
    have hbase : M.IsBase (J : Set (Fin 8)) := by
      apply (example_isBase second J).mpr
      simpa only [exampleFinset_coe] using hJ
    have hj : M.Indep ((J ∩ S : Finset (Fin 8)) : Set (Fin 8)) :=
      hbase.indep.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
    rw [← (matroidFinsetRank_eq_card_iff M _).mpr hj]
    exact ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr Finset.inter_subset_right))
      (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne

private def exampleRankProfile (second : Bool) : Multiset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin 8)).powerset).val.map fun S => (exampleRankOn second S, S.card)

-- Record a finite enumeration as a table of values and their multiplicities.
private def profileMultiset {α : Type*} (table : List (α × ℕ)) : Multiset α :=
  (table.flatMap fun p => List.replicate p.2 p.1 : List α)

private theorem profileMultiset_sum_map {α R : Type*} [AddCommMonoid R]
    (table : List (α × ℕ)) (f : α → R) :
    ((profileMultiset table).map f).sum = (table.map fun p => p.2 • f p.1).sum := by
  induction table with
  | nil => simp [profileMultiset]
  | cons p tail ih =>
    simpa [profileMultiset, List.flatMap_cons, List.map_append, List.map_replicate,
      List.sum_append, List.sum_replicate] using congrArg (p.2 • f p.1 + ·) ih

private def rankProfileTable : List ((ℕ × ℕ) × ℕ) :=
  [((0, 0), 1), ((1, 1), 8), ((2, 2), 28), ((2, 3), 2), ((3, 3), 54), ((3, 4), 19),
    ((3, 5), 3), ((4, 4), 51), ((4, 5), 53), ((4, 6), 28), ((4, 7), 8), ((4, 8), 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem exampleRankProfile_eq_table (second : Bool) :
    exampleRankProfile second = profileMultiset rankProfileTable := by
  cases second <;> decide +kernel

/-- Both ternary matroids have the same explicit ordinary Tutte polynomial. -/
theorem matroidTutteCounterexample_tutte_value (second : Bool) :
    let x := MvPolynomial.X false
    let y := MvPolynomial.X true
    matroidTuttePolynomial (matroidTutteCounterexample second) =
      x^4 + 4*x^3 + 2*x^2*y + 8*x^2 + 3*x*y^2 + 9*x*y + 6*x +
        y^4 + 4*y^3 + 7*y^2 + 6*y := by
  classical
  let f (p : ℕ × ℕ) := (MvPolynomial.X false - 1 : MvPolynomial Bool ℤ) ^ (4 - p.1) *
    (MvPolynomial.X true - 1) ^ (p.2 - p.1)
  have he : matroidTuttePolynomial (matroidTutteCounterexample second) =
      ((exampleRankProfile second).map f).sum := by
    have hE : (matroidTutteCounterexample second).E.toFinset = Finset.univ :=
      Set.toFinset_eq_univ.mpr (example_ground second)
    rw [matroidTuttePolynomial, matroidTutteCounterexample_rank, hE]
    simp only [exampleRankProfile, Multiset.map_map, exampleRankOn_eq]
    rfl
  rw [he, exampleRankProfile_eq_table, profileMultiset_sum_map]
  simp only [rankProfileTable, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f, nsmul_eq_mul]
  norm_num
  ring

theorem matroidTutteCounterexample_tutte_eq :
    matroidTuttePolynomial (matroidTutteCounterexample false) =
      matroidTuttePolynomial (matroidTutteCounterexample true) := by
  rw [matroidTutteCounterexample_tutte_value false, matroidTutteCounterexample_tutte_value true]

/-- Simplicity is witnessed by independence of every ground pair. -/
theorem matroidTutteCounterexample_simple (second : Bool) :
    matroidSimple (matroidTutteCounterexample second) := by
  apply (matroidSimple_iff_smallSetsIndependent _).mpr
  exact fun S _ hS => matroidTutteCounterexample_smallSetsIndependent second S hS

private def exampleCircuit (second : Bool) (C : Finset (Fin 8)) : Prop :=
  ¬ exampleIndep second C ∧ ∀ e ∈ C, exampleIndep second (C.erase e)

private instance (second : Bool) (C : Finset (Fin 8)) : Decidable (exampleCircuit second C) :=
  inferInstanceAs (Decidable (¬ exampleIndep second C ∧ ∀ e ∈ C, exampleIndep second (C.erase e)))

private def exampleCircuits (second : Bool) : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Fin 8)).powerset.filter (exampleCircuit second)

private theorem exampleCircuits_eq (second : Bool) :
    matroidCircuitFinsets (matroidTutteCounterexample second) = exampleCircuits second := by
  ext C
  simp only [mem_matroidCircuitFinsets, exampleCircuits, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep,
    Matroid.dep_iff, example_ground, Set.subset_univ, and_true, ← Finset.coe_erase,
    exampleIndep_iff, Finset.mem_coe, exampleCircuit]

private def exampleClosure (second : Bool) (C : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter fun e => exampleRankOn second (insert e C) = exampleRankOn second C

private theorem exampleClosure_eq (second : Bool) (C : Finset (Fin 8)) :
    (exampleClosure second C : Set (Fin 8)) =
      (matroidTutteCounterexample second).closure (C : Set (Fin 8)) := by
  let M := matroidTutteCounterexample second
  ext e
  simp only [exampleClosure, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    ← exampleRankOn_eq, matroidFinsetRank, Finset.coe_insert]
  change (M.eRk (insert e (C : Set (Fin 8)))).toNat = (M.eRk (C : Set (Fin 8))).toNat ↔
    e ∈ M.closure (C : Set (Fin 8))
  constructor
  · intro h
    by_contra hc
    have he : e ∈ M.E := by simp [M, example_ground]
    have hsucc : (M.eRk (insert e (C : Set (Fin 8)))).toNat =
        (M.eRk (C : Set (Fin 8))).toNat + 1 := by
      rw [M.eRk_insert_eq_add_one (X := (C : Set (Fin 8))) ⟨he, hc⟩,
        ENat.toNat_add (M.isRkFinite_of_finite C.finite_toSet).eRk_lt_top.ne (by simp)]
      simp
    rw [h] at hsucc
    omega
  · intro h
    rw [← M.eRk_closure_eq (insert e (C : Set (Fin 8))),
      Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

private def exampleWeight (second : Bool) (C : Finset (Fin 8)) : ℕ :=
  (((Finset.univ \ exampleClosure second C).powerset).filter fun I =>
    exampleRankOn second (I ∪ C) = I.card + exampleRankOn second C).card

private theorem exampleWeight_eq (second : Bool) (C : Finset (Fin 8)) :
    matroidCircuitContractionCount (matroidTutteCounterexample second) C = exampleWeight second C := by
  classical
  let M := matroidTutteCounterexample second
  let F := M.closure (C : Set (Fin 8))
  have hF : (exampleClosure second C : Set (Fin 8)) = F := exampleClosure_eq second C
  obtain ⟨B, hB⟩ := M.exists_isBasis F (M.closure_subset_ground _)
  have hBcard : B.toFinset.card = exampleRankOn second C := by
    rw [← exampleRankOn_eq, matroidFinsetRank, ← M.eRk_closure_eq,
      ← hB.encard_eq_eRk, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  change matroidIndependentSetCount (M ／ F) = exampleWeight second C
  unfold matroidIndependentSetCount exampleWeight
  congr 1
  ext I
  simp only [Set.mem_toFinset, mem_matroidIndependenceFamily, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_sdiff, Finset.subset_univ, true_and, ← Finset.disjoint_coe, hF]
  rw [hB.contract_indep_iff]
  have hRankTest (hd : Disjoint (I : Set (Fin 8)) F) :
      M.Indep ((I : Set (Fin 8)) ∪ B) ↔
        exampleRankOn second (I ∪ C) = I.card + exampleRankOn second C := by
    have hdB : Disjoint I B.toFinset :=
      Finset.disjoint_coe.mp (by simpa only [Set.coe_toFinset] using hd.mono_right hB.subset)
    have hr : matroidFinsetRank M (I ∪ B.toFinset) = exampleRankOn second (I ∪ C) := by
      rw [← exampleRankOn_eq, matroidFinsetRank, matroidFinsetRank, Finset.coe_union, Finset.coe_union,
        Set.coe_toFinset, ← M.eRk_union_closure_right_eq (I : Set (Fin 8)) (C : Set (Fin 8))]
      exact congrArg ENat.toNat (by simpa only [Set.union_comm] using hB.eRk_eq_eRk_union (I : Set (Fin 8)))
    rw [← Set.coe_toFinset B, ← Finset.coe_union, ← matroidFinsetRank_eq_card_iff, hr,
      Finset.card_union_of_disjoint hdB, hBcard]
  exact ⟨fun h => ⟨h.2.symm, (hRankTest h.2.symm).mp h.1⟩,
    fun h => ⟨(hRankTest h.1).mpr h.2, h.1.symm⟩⟩

-- Each row gives the circuit size, closure size, and contraction count.
private def exampleCircuitProfile (second : Bool) : Multiset (ℕ × ℕ × ℕ) :=
  (exampleCircuits second).val.map
    fun C => (C.card, (exampleClosure second C).card, exampleWeight second C)

private def circuitProfileTable : Bool → List ((ℕ × ℕ × ℕ) × ℕ)
  | false => [((3, 3, 14), 2), ((4, 4, 5), 2), ((4, 5, 4), 7), ((5, 8, 1), 8)]
  | true => [((3, 3, 14), 1), ((3, 3, 15), 1), ((4, 5, 4), 9), ((5, 8, 1), 9)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem exampleCircuitProfile_eq_table (second : Bool) :
    exampleCircuitProfile second = profileMultiset (circuitProfileTable second) := by
  cases second <;> decide +kernel

private theorem exampleActualCircuitProfile_eq_table (second : Bool) :
    let M := matroidTutteCounterexample second
    (matroidCircuitFinsets M).val.map (fun C : Finset (Fin 8) =>
      (C.card, (M.closure (C : Set (Fin 8))).ncard, matroidCircuitContractionCount M C)) =
        profileMultiset (circuitProfileTable second) := by
  change _ = _
  rw [← exampleCircuitProfile_eq_table, exampleCircuitProfile, exampleCircuits_eq]
  apply Multiset.map_congr rfl
  intro C _
  rw [exampleWeight_eq, ← exampleClosure_eq, Set.ncard_coe_finset]

/-- The actual circuit profiles, with entries giving circuit size, closure size
and the number of independent sets of the closure contraction. -/
theorem matroidTutteCounterexample_circuitProfile (second : Bool) :
    let M := matroidTutteCounterexample second
    (matroidCircuitFinsets M).val.map (fun C : Finset (Fin 8) =>
      (C.card, (M.closure (C : Set (Fin 8))).ncard, matroidCircuitContractionCount M C)) =
        if second then
          Multiset.replicate 1 (3, 3, 14) + Multiset.replicate 1 (3, 3, 15) +
            Multiset.replicate 9 (4, 5, 4) + Multiset.replicate 9 (5, 8, 1)
        else
          Multiset.replicate 2 (3, 3, 14) + Multiset.replicate 2 (4, 4, 5) +
            Multiset.replicate 7 (4, 5, 4) + Multiset.replicate 8 (5, 8, 1) := by
  dsimp only
  rw [exampleActualCircuitProfile_eq_table]
  cases second <;> decide

/-- The circuit-contraction polynomials for the two ternary matroids. -/
theorem matroidTutteCounterexample_circuitPolynomial (second : Bool) :
    let X := (Polynomial.X : Polynomial ℕ)
    matroidCircuitPolynomial (matroidTutteCounterexample second) =
      if second then 29 • X^2 + 36 • X^3 + 9 • X^4
      else 28 • X^2 + 38 • X^3 + 8 • X^4 := by
  let w (p : ℕ × ℕ × ℕ) : Polynomial ℕ := p.2.2 • Polynomial.X ^ (p.1 - 1)
  have he := congrArg (fun p : Multiset (ℕ × ℕ × ℕ) => (p.map w).sum)
    (exampleActualCircuitProfile_eq_table second)
  rw [Multiset.map_map, profileMultiset_sum_map] at he
  change matroidCircuitPolynomial (matroidTutteCounterexample second) = _ at he
  rw [he]
  cases second <;>
    simp [circuitProfileTable, w, nsmul_eq_mul] <;> ring

private def exampleIndependentFinsets (second : Bool) : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Fin 8)).powerset.filter (exampleIndep second)

open scoped Classical in
private theorem exampleIndependentFinsets_eq (second : Bool) :
    (matroidIndependenceFamily (matroidTutteCounterexample second)).toFinset =
      exampleIndependentFinsets second := by
  ext S
  simp [exampleIndependentFinsets, mem_matroidIndependenceFamily, exampleIndep_iff]

private def exampleIndependentSizes (second : Bool) : Multiset ℕ :=
  (exampleIndependentFinsets second).val.map Finset.card

private def independenceProfileTable : List (ℕ × ℕ) :=
  [(0, 1), (1, 8), (2, 28), (3, 54), (4, 51)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem exampleIndependentSizes_eq_table (second : Bool) :
    exampleIndependentSizes second = profileMultiset independenceProfileTable := by
  cases second <;> decide +kernel

/-- The two examples have the same independence polynomial with the stated coefficients. -/
theorem matroidTutteCounterexample_independencePolynomial (second : Bool) :
    let X := (Polynomial.X : Polynomial ℚ)
    faceEnumerator (matroidIndependenceFamily (matroidTutteCounterexample second)) =
      1 + 8 • X + 28 • X^2 + 54 • X^3 + 51 • X^4 := by
  let f (k : ℕ) : Polynomial ℚ := Polynomial.X ^ k
  have he : faceEnumerator (matroidIndependenceFamily (matroidTutteCounterexample second)) =
      ((exampleIndependentSizes second).map f).sum := by
    rw [faceEnumerator, exampleIndependentFinsets_eq, exampleIndependentSizes, Multiset.map_map]
    rfl
  rw [he, exampleIndependentSizes_eq_table, profileMultiset_sum_map]
  simp [independenceProfileTable, f, nsmul_eq_mul]
  ring

theorem matroidTutteCounterexample_faceContribution (second : Bool) :
    faceSizeSphereCount (matroidIndependenceFamily (matroidTutteCounterexample second)) = 309 := by
  let f (k : ℕ) := k.choose 3 + (k - 1).choose 3
  have he : faceSizeSphereCount (matroidIndependenceFamily (matroidTutteCounterexample second)) =
      ((exampleIndependentSizes second).map f).sum := by
    rw [faceSizeSphereCount, exampleIndependentFinsets_eq, exampleIndependentSizes, Multiset.map_map]
    rfl
  rw [he, exampleIndependentSizes_eq_table, profileMultiset_sum_map]
  decide

theorem matroidTutteCounterexample_circuitContribution (second : Bool) :
    let M := matroidTutteCounterexample second
    (∑ C ∈ matroidCircuitFinsets M, (C.card - 1).choose 3 * matroidCircuitContractionCount M C) =
      if second then 72 else 70 := by
  dsimp only
  let f (p : ℕ × ℕ × ℕ) := (p.1 - 1).choose 3 * p.2.2
  have he := congrArg (fun p : Multiset (ℕ × ℕ × ℕ) => (p.map f).sum)
    (exampleActualCircuitProfile_eq_table second)
  rw [Multiset.map_map, profileMultiset_sum_map] at he
  change (∑ C ∈ matroidCircuitFinsets (matroidTutteCounterexample second),
    (C.card - 1).choose 3 * matroidCircuitContractionCount (matroidTutteCounterexample second) C) = _ at he
  rw [he]
  cases second <;> decide

theorem matroidTutteCounterexample_sphereCounts :
    explicitGlobalSphereCount (matroidIndependenceFamily (matroidTutteCounterexample false)) = 379 ∧
      explicitGlobalSphereCount (matroidIndependenceFamily (matroidTutteCounterexample true)) = 381 := by
  simp only [matroidExplicitGlobalSphereCount_circuitFormula, matroidTutteCounterexample_faceContribution,
    matroidTutteCounterexample_circuitContribution, Bool.false_eq_true, ite_false, ite_true]
  decide

/-- The ordinary Tutte polynomial does not determine the scale-two Rips sphere count. -/
theorem matroidSphereCount_not_determined_by_tutte :
    ∃ M N : Matroid (Fin 8), matroidTuttePolynomial M = matroidTuttePolynomial N ∧
      explicitGlobalSphereCount (matroidIndependenceFamily M) ≠
        explicitGlobalSphereCount (matroidIndependenceFamily N) := by
  refine ⟨_, _, matroidTutteCounterexample_tutte_eq, ?_⟩
  rw [matroidTutteCounterexample_sphereCounts.1, matroidTutteCounterexample_sphereCounts.2]
  decide

/-- The two explicit ternary witnesses have different scale-two Rips homotopy types. -/
theorem matroidTutteCounterexample_no_rips_homotopy_equiv :
    ¬ Nonempty (geometricRealization (scaleTwoRipsComplex
      (matroidIndependenceFamily (matroidTutteCounterexample false))) ≃ₕ
      geometricRealization (scaleTwoRipsComplex
        (matroidIndependenceFamily (matroidTutteCounterexample true)))) := by
  let M := matroidTutteCounterexample false
  let N := matroidTutteCounterexample true
  intro h
  have hcount := (scaleTwoRips_equiv_iff_sphereCount_eq
    (matroidIndependenceFamily_downClosed M) (matroidIndependenceFamily_nonempty M)
    (matroidIndependenceFamily_downClosed N) (matroidIndependenceFamily_nonempty N)).mp h
  dsimp only [M, N] at hcount
  rw [matroidTutteCounterexample_sphereCounts.1, matroidTutteCounterexample_sphereCounts.2] at hcount
  omega

/-- Two simple rank-four matroids with the same Tutte polynomial give
different homotopy types of the actual scale-two realizations. -/
theorem matroidRipsHomotopyType_not_determined_by_tutte :
    ∃ M N : Matroid (Fin 8), M.E = Set.univ ∧ N.E = Set.univ ∧
      M.eRank.toNat = 4 ∧ N.eRank.toNat = 4 ∧ matroidSimple M ∧ matroidSimple N ∧
      matroidTuttePolynomial M = matroidTuttePolynomial N ∧
      ¬ Nonempty (geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily M)) ≃ₕ
        geometricRealization (scaleTwoRipsComplex (matroidIndependenceFamily N))) :=
  ⟨_, _, example_ground false, example_ground true,
    matroidTutteCounterexample_rank false, matroidTutteCounterexample_rank true,
    matroidTutteCounterexample_simple false, matroidTutteCounterexample_simple true,
    matroidTutteCounterexample_tutte_eq, matroidTutteCounterexample_no_rips_homotopy_equiv⟩

end DaisyRips
