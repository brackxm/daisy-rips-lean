/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.SmallNonfaceCounts
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

open Finset Set SimpleGraph
open scoped Classical

namespace DaisyRips

/-- A literal minimal nonface: it is absent, and every proper subset is a face. -/
def IsMinimalNonface {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (C : Finset α) : Prop :=
  C∉D ∧ ∀ B : Finset α,B ⊂ C → B∈D

def MinimalNonfaceSizeBound {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (d : ℕ) : Prop :=
  ∀ C : Finset α,IsMinimalNonface D C → C.card≤d

/-- Every finite nonface contains a genuine minimal nonface, by selecting an
actual cardinality-minimal bad member of its finite powerset. The ground
set itself need not be finite. -/
theorem exists_minimalNonface_subset {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (T : Finset α) (hT : T∉D) :
    ∃ C : Finset α,C⊆T ∧ IsMinimalNonface D C := by
  classical
  let bad : Finset (Finset α) := T.powerset.filter (fun C=>C∉D)
  have hbad : bad.Nonempty := ⟨T,by simp [bad,hT]⟩
  obtain ⟨C,hC,hmin⟩ := Finset.exists_min_image bad Finset.card hbad
  have hCT : C⊆T := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  have hCn : C∉D := (Finset.mem_filter.mp hC).2
  refine ⟨C,hCT,hCn,?_⟩
  intro B hBC
  by_contra hB
  have hBT : B⊆T := (Finset.ssubset_iff_subset_ne.mp hBC).1.trans hCT
  have hBbad : B∈bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBT,hB⟩
  have hle : C.card≤B.card := hmin B hBbad
  exact (not_le_of_gt (Finset.card_lt_card hBC)) hle

/-- A deletion leaves a face exactly when it meets every contained minimal nonface. -/
theorem mem_faceDeletionIndices_iff_minimalNonfaces {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (T : Finset α) (i : α) :
    i ∈ faceDeletionIndices D T ↔
      i ∈ T ∧ ∀ C ⊆ T, IsMinimalNonface D C → i ∈ C := by
  rw [mem_faceDeletionIndices]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h C hCT hC
    by_contra hn
    exact hC.1 (hD h (Finset.subset_erase.mpr ⟨hCT, hn⟩))
  · intro h
    by_contra hn
    obtain ⟨C, hC, hmin⟩ := exists_minimalNonface_subset D (T.erase i) hn
    exact (Finset.notMem_erase i T) (hC (h C (hC.trans (Finset.erase_subset _ _)) hmin))

/-- In degree four, a contributing nonface contains a unique minimal nonface
and that minimal nonface has cardinality four. -/
theorem faceDeletionIndices_card_gt_three_iff_unique_four {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (hmin : MinimalNonfaceSizeBound D 4)
    {T : Finset α} (hT : T ∉ D) :
    3 < (faceDeletionIndices D T).card ↔
      ∃ C : Finset α, C.card = 4 ∧ C ⊆ T ∧ IsMinimalNonface D C ∧
        ∀ C' ⊆ T, IsMinimalNonface D C' → C' = C := by
  constructor
  · intro hcard
    have heq (C : Finset α) (hCT : C ⊆ T) (hC : IsMinimalNonface D C) :
        faceDeletionIndices D T = C := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by have := hmin C hC; omega)
      exact ((mem_faceDeletionIndices_iff_minimalNonfaces hD T i).mp hi).2 C hCT hC
    obtain ⟨C, hCT, hC⟩ := exists_minimalNonface_subset D T hT
    have hCeq := heq C hCT hC
    rw [hCeq] at hcard
    exact ⟨C, by have := hmin C hC; omega, hCT, hC, fun C' hC'T hC' =>
      (heq C' hC'T hC').symm.trans hCeq⟩
  · rintro ⟨C, hcard, hCT, _, huniq⟩
    have hsub : C ⊆ faceDeletionIndices D T := fun i hi =>
      (mem_faceDeletionIndices_iff_minimalNonfaces hD T i).mpr
        ⟨hCT hi, fun C' hC'T hC' => (huniq C' hC'T hC').symm ▸ hi⟩
    have := Finset.card_le_card hsub
    omega

/-- The literal bound on all minimal nonfaces implies the actual small
witness condition used in the obstruction hierarchy. -/
theorem MinimalNonfaceSizeBound.smallNonfaceWitnesses {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} {d : ℕ} (h : MinimalNonfaceSizeBound D d) :
    SmallNonfaceWitnesses D d := by
  intro T hT
  obtain ⟨C,hCT,hC⟩ := exists_minimalNonface_subset D T hT
  exact ⟨C,hCT,hC.1,h C hC⟩

/-- Conversely, a small bad subset of a minimal nonface must be that whole
minimal nonface. No finite-ground or downclosedness premise is needed. -/
theorem SmallNonfaceWitnesses.minimalNonfaceSizeBound {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} {d : ℕ} (h : SmallNonfaceWitnesses D d) :
    MinimalNonfaceSizeBound D d := by
  intro C hC
  obtain ⟨B,hBC,hBn,hsize⟩ := h C hC.1
  by_cases he : B=C
  · simpa only [he] using hsize
  · exact False.elim (hBn (hC.2 B (Finset.ssubset_iff_subset_ne.mpr ⟨hBC,he⟩)))

theorem minimalNonfaceSizeBound_iff_smallNonfaceWitnesses {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (d : ℕ) :
    MinimalNonfaceSizeBound D d ↔ SmallNonfaceWitnesses D d :=
  ⟨MinimalNonfaceSizeBound.smallNonfaceWitnesses,
    SmallNonfaceWitnesses.minimalNonfaceSizeBound⟩

theorem SmallNonfaceWitnesses.mono {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} {d e : ℕ} (h : SmallNonfaceWitnesses D d) (hde : d≤e) :
    SmallNonfaceWitnesses D e := by
  intro T hT
  obtain ⟨C,hCT,hC,hsize⟩ := h T hT
  exact ⟨C,hCT,hC,hsize.trans hde⟩

/-- The obstruction count vanishes at levels at least the assumed size bound
on minimal nonfaces. -/
theorem illegalInsertionObstructionCount_eq_zero_of_minimal_nonfaces
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)} {d a : ℕ}
    (hD : DownClosed D) (hmin : MinimalNonfaceSizeBound D d) (ha : d≤a) :
    illegalInsertionObstructionCount D a=0 :=
  illegalInsertionObstructionCount_eq_zero_of_small_nonfaces hD hmin.smallNonfaceWitnesses ha

theorem explicitGlobalSphereCount_eq_faceSize_of_minimal_nonfaces_degree_three
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hmin : MinimalNonfaceSizeBound D 3) :
    explicitGlobalSphereCount D=faceSizeSphereCount D :=
  explicitGlobalSphereCount_eq_faceSize_of_degree_three hD hmin.smallNonfaceWitnesses

theorem explicitGlobalSphereCount_eq_degree_four_of_minimal_nonfaces
    {α : Type*} [LinearOrder α] [Fintype α] {D : Set (Finset α)}
    (hD : DownClosed D) (hmin : MinimalNonfaceSizeBound D 4) :
    explicitGlobalSphereCount D=faceSizeSphereCount D+illegalInsertionObstructionCount D 3 :=
  explicitGlobalSphereCount_eq_degree_four_correction hD hmin.smallNonfaceWitnesses

/-- The actual independence family, including its empty face. -/
def graphIndependenceFamily {α : Type*} (G : SimpleGraph α) : Set (Finset α) :=
  {S | G.IsIndepSet (S : Set α)}

theorem graphIndependenceFamily_downClosed {α : Type*} (G : SimpleGraph α) :
    DownClosed (graphIndependenceFamily G) := by
  intro A B hA hBA x hx y hy hxy
  exact hA (hBA hx) (hBA hy) hxy

/-- Every nonindependent finite set contains an actual adjacent pair, which
is itself a nonface of size at most two. -/
theorem graphIndependenceFamily_small_nonfaces {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) : SmallNonfaceWitnesses (graphIndependenceFamily G) 2 := by
  classical
  intro T hT
  have hn : ¬∀ a : α,a∈T → ∀ b : α,b∈T → a≠b → ¬G.Adj a b := hT
  push Not at hn
  obtain ⟨a,ha,b,hb,hab,hG⟩ := hn
  refine ⟨{a,b},?_,?_,Finset.card_le_two⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ha
    · rcases Finset.mem_singleton.mp hx with rfl
      exact hb
  · intro hpair
    exact hpair (by simp) (by simp) hab hG

theorem graphIndependenceFamily_minimal_nonfaces {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) : MinimalNonfaceSizeBound (graphIndependenceFamily G) 2 :=
  (graphIndependenceFamily_small_nonfaces G).minimalNonfaceSizeBound

/-- The graph-independence face-size identity is derived from actual
nonindependence witnesses, rather than assumed as a flag-family premise. -/
theorem explicitGlobalSphereCount_graphIndependenceFamily {α : Type*}
    [LinearOrder α] [Fintype α] (G : SimpleGraph α) :
    explicitGlobalSphereCount (graphIndependenceFamily G)=
      faceSizeSphereCount (graphIndependenceFamily G) :=
  explicitGlobalSphereCount_eq_faceSize_of_degree_three
    (graphIndependenceFamily_downClosed G)
    ((graphIndependenceFamily_small_nonfaces G).mono (by omega))

end DaisyRips
