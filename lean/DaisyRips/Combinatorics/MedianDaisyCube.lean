/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.DaisyCubeMetric
import DaisyRips.Combinatorics.MinimalNonfaceCounts

open Finset SimpleGraph
open scoped symmDiff

namespace DaisyRips

/-- In a median graph each triple has a unique common point of the three
pairwise geodesic intervals. -/
def IsMedianGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ a b c : V, ∃! m : V,
    G.dist a m + G.dist m b = G.dist a b ∧
    G.dist a m + G.dist m c = G.dist a c ∧
    G.dist b m + G.dist m c = G.dist b c

/-- The simplex graph has the cliques of the original graph as vertices,
with edges given by the insertion or deletion of one coordinate. -/
def simplexGraph {α : Type*} [DecidableEq α] (G : SimpleGraph α) :=
  booleanDownsetGraph (graphIndependenceFamily Gᶜ)

variable {α : Type*} [DecidableEq α]

/-- Coordinates in at least two of three supports. -/
def majoritySupport (A B C : Finset α) : Finset α :=
  (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)

private theorem hamming_between_iff (A B M : Finset α) :
    (A ∆ M).card + (M ∆ B).card = (A ∆ B).card ↔ A ∩ B ⊆ M ∧ M ⊆ A ∪ B := by
  let I := (A ∆ M) ∩ (M ∆ B)
  have hu : (A ∆ M) ∪ (M ∆ B) = (A ∆ B) ∪ I := by
    ext i
    simp only [I, Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  have hd : Disjoint (A ∆ B) I := by
    rw [Finset.disjoint_left]
    intro i
    simp only [I, Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  have hcard := Finset.card_union_add_card_inter (A ∆ M) (M ∆ B)
  rw [hu, Finset.card_union_of_disjoint hd] at hcard
  change (A ∆ B).card + I.card + I.card = _ at hcard
  have hzero : (A ∆ M).card + (M ∆ B).card = (A ∆ B).card ↔ I = ∅ := by
    rw [← Finset.card_eq_zero]
    omega
  rw [hzero]
  constructor
  · intro hn
    have hnot (i : α) : i ∉ I := by simp [hn]
    constructor
    · intro i hi
      specialize hnot i
      simp only [I, Finset.mem_inter, Finset.mem_symmDiff] at hi hnot
      tauto
    · intro i hi
      specialize hnot i
      simp only [I, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union] at hnot ⊢
      tauto
  · rintro ⟨hl, hu⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hl' : i ∈ A ∩ B → i ∈ M := @hl i
    have hu' : i ∈ M → i ∈ A ∪ B := @hu i
    simp only [I, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union] at hi hl' hu'
    tauto

private theorem hamming_median_iff (A B C M : Finset α) :
    ((A ∆ M).card + (M ∆ B).card = (A ∆ B).card ∧
    (A ∆ M).card + (M ∆ C).card = (A ∆ C).card ∧
    (B ∆ M).card + (M ∆ C).card = (B ∆ C).card) ↔ M = majoritySupport A B C := by
  simp only [hamming_between_iff]
  constructor
  · rintro ⟨⟨hab, hAB⟩, ⟨hac, hAC⟩, ⟨hbc, hBC⟩⟩
    ext i
    have hab' : i ∈ A ∩ B → i ∈ M := @hab i
    have hac' : i ∈ A ∩ C → i ∈ M := @hac i
    have hbc' : i ∈ B ∩ C → i ∈ M := @hbc i
    have hAB' : i ∈ M → i ∈ A ∪ B := @hAB i
    have hAC' : i ∈ M → i ∈ A ∪ C := @hAC i
    have hBC' : i ∈ M → i ∈ B ∪ C := @hBC i
    simp only [majoritySupport, Finset.mem_inter, Finset.mem_union] at hab' hac' hbc' hAB' hAC' hBC' ⊢
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;>
      simp [ha, hb, hc] at hab' hac' hbc' hAB' hAC' hBC' ⊢ <;> assumption
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro i hi <;>
      simp only [majoritySupport, Finset.mem_inter, Finset.mem_union] at hi ⊢ <;> tauto

private theorem majoritySupport_mem {D : Set (Finset α)} (hD : DownClosed D)
    (hflag : MinimalNonfaceSizeBound D 2) {A B C : Finset α} (ha : A ∈ D) (hb : B ∈ D)
    (hc : C ∈ D) : majoritySupport A B C ∈ D := by
  by_contra hn
  obtain ⟨T, hT, hmin⟩ := exists_minimalNonface_subset D _ hn
  have hsmall := hflag T hmin
  have hpair (i j : α) (hi : i ∈ majoritySupport A B C) (hj : j ∈ majoritySupport A B C) :
      ({i, j} : Finset α) ∈ D := by
    have h : (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ (i ∈ C ∧ j ∈ C) := by
      simp only [majoritySupport, Finset.mem_inter, Finset.mem_union] at hi hj
      tauto
    rcases h with h | h | h
    · exact hD ha (Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2))
    · exact hD hb (Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2))
    · exact hD hc (Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2))
  have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · have he := Finset.card_eq_zero.mp hzero
    exact hmin.1 (he ▸ hD ha (Finset.empty_subset _))
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
    have hi := hT (Finset.mem_singleton_self i)
    exact hmin.1 (by simpa using hpair i i hi hi)
  · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp htwo
    exact hmin.1 (hpair i j (hT (by simp)) (hT (by simp)))

private theorem median_majoritySupport_iff {D : Set (Finset α)} (hD : DownClosed D)
    (A B C M : D) :
    (∃ h : majoritySupport A.val B.val C.val ∈ D, M = ⟨_, h⟩) ↔
    ((booleanDownsetGraph D).dist A M + (booleanDownsetGraph D).dist M B =
        (booleanDownsetGraph D).dist A B ∧
      (booleanDownsetGraph D).dist A M + (booleanDownsetGraph D).dist M C =
        (booleanDownsetGraph D).dist A C ∧
      (booleanDownsetGraph D).dist B M + (booleanDownsetGraph D).dist M C =
        (booleanDownsetGraph D).dist B C) := by
  simp only [booleanDownsetGraph_dist_eq hD, hamming_median_iff]
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · intro h
    exact ⟨h ▸ M.prop, Subtype.ext h⟩

/-- A nonempty daisy cube is median exactly when its support downset is flag. -/
theorem booleanDownsetGraph_isMedianGraph_iff {D : Set (Finset α)} (hD : DownClosed D)
    (hne : D.Nonempty) :
    IsMedianGraph (booleanDownsetGraph D) ↔ MinimalNonfaceSizeBound D 2 := by
  constructor
  · rintro ⟨_, hm⟩ T hmin
    by_contra! hlarge
    obtain ⟨P, hPT, hP⟩ := Finset.exists_subset_card_eq (s := T) (n := 3) (by omega)
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hP
    have hi : i ∈ T := hPT (by simp)
    have hj : j ∈ T := hPT (by simp)
    have hk : k ∈ T := hPT (by simp)
    let A : D := ⟨T.erase i, hmin.2 _ (Finset.erase_ssubset hi)⟩
    let B : D := ⟨T.erase j, hmin.2 _ (Finset.erase_ssubset hj)⟩
    let C : D := ⟨T.erase k, hmin.2 _ (Finset.erase_ssubset hk)⟩
    obtain ⟨M, hM, _⟩ := hm A B C
    obtain ⟨hmem, _⟩ := (median_majoritySupport_iff hD A B C M).mpr hM
    have he : majoritySupport A.val B.val C.val = T := by
      ext x
      simp only [A, B, C, majoritySupport, Finset.mem_union, Finset.mem_inter, Finset.mem_erase]
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hxk : x = k <;> simp_all
    exact hmin.1 (he ▸ hmem)
  · intro hflag
    refine ⟨booleanDownsetGraph_connected hD hne, fun A B C => ?_⟩
    have hm := majoritySupport_mem hD hflag A.prop B.prop C.prop
    let M : D := ⟨majoritySupport A.val B.val C.val, hm⟩
    refine ⟨M, (median_majoritySupport_iff hD A B C M).mp ⟨hm, rfl⟩, ?_⟩
    intro N hN
    obtain ⟨_, h⟩ := (median_majoritySupport_iff hD A B C N).mpr hN
    exact h

private theorem IsMedianGraph.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsMedianGraph G) (e : G ≃g H) : IsMedianGraph H := by
  refine ⟨e.connected_iff.mp h.1, fun a b c => ?_⟩
  obtain ⟨m, hm, uniq⟩ := h.2 (e.symm a) (e.symm b) (e.symm c)
  have he : e.symm (e m) = m := e.toEquiv.symm_apply_apply m
  refine ⟨e m, ?_, ?_⟩
  · simp only [← e.symm.dist_eq, he]
    exact hm
  · intro j hj
    apply e.symm.injective
    rw [he]
    apply uniq
    simpa only [e.symm.dist_eq] using hj

private theorem simplexGraph_isMedianGraph (G : SimpleGraph α) : IsMedianGraph (simplexGraph G) :=
  (booleanDownsetGraph_isMedianGraph_iff (graphIndependenceFamily_downClosed Gᶜ)
    ⟨∅, by simp [graphIndependenceFamily]⟩).mpr (graphIndependenceFamily_minimal_nonfaces Gᶜ)

/-- The graph on the supported coordinates having the two-element faces as edges. -/
def supportedFaceGraph (D : Set (Finset α)) : SimpleGraph {i : α // ({i} : Finset α) ∈ D} where
  Adj i j := i ≠ j ∧ ({i.val, j.val} : Finset α) ∈ D
  symm.symm i j h := ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩
  loopless.irrefl i h := h.1 rfl

/-- A flag downset is the clique family of its graph on supported coordinates.
Passing to the support accounts for coordinates whose singleton is missing. -/
noncomputable def booleanDownsetGraph_iso_simplexGraph {D : Set (Finset α)}
    (hD : DownClosed D) (hne : D.Nonempty) (hf : MinimalNonfaceSizeBound D 2) :
    booleanDownsetGraph D ≃g simplexGraph (supportedFaceGraph D) := by
  classical
  let p : α → Prop := fun i => ({i} : Finset α) ∈ D
  let e : Subtype p ↪ α := Function.Embedding.subtype p
  let G := supportedFaceGraph D
  have he (S : D) : (S.val.subtype p).map e = S.val :=
    Finset.subtype_map_of_mem fun i hi => hD S.prop (Finset.singleton_subset_iff.mpr hi)
  have hclique (S : Finset (Subtype p)) : S ∈ graphIndependenceFamily Gᶜ ↔ S.map e ∈ D := by
    have hpair : S ∈ graphIndependenceFamily Gᶜ ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        ({i.val, j.val} : Finset α) ∈ D := by
      change (∀ ⦃i⦄, i ∈ (S : Set (Subtype p)) → ∀ ⦃j⦄, j ∈ (S : Set (Subtype p)) →
        i ≠ j → ¬ Gᶜ.Adj i j) ↔ _
      simp [SimpleGraph.compl_adj, G, supportedFaceGraph, imp_and]
    rw [hpair]
    constructor
    · intro h
      by_contra hn
      obtain ⟨T, hT, hmin⟩ := exists_minimalNonface_subset D _ hn
      have hsize := hf T hmin
      have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
      rcases hcases with hzero | hone | htwo
      · have ht := Finset.card_eq_zero.mp hzero
        obtain ⟨U, hU⟩ := hne
        exact hmin.1 (ht ▸ hD hU (Finset.empty_subset _))
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (hT (Finset.mem_singleton_self i))
        exact hmin.1 x.prop
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp htwo
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hT (Finset.mem_insert_self i _))
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (hT (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
        exact hmin.1 (h x hx y hy (fun eq => hij (congrArg Subtype.val eq)))
    · intro h i hi j hj _
      exact hD h (Finset.insert_subset (Finset.mem_map_of_mem e hi)
        (Finset.singleton_subset_iff.mpr (Finset.mem_map_of_mem e hj)))
  let f : D ≃ graphIndependenceFamily Gᶜ :=
    { toFun := fun S => ⟨S.val.subtype p, (hclique _).mpr (by rw [he]; exact S.prop)⟩
      invFun := fun S => ⟨S.val.map e, (hclique _).mp S.prop⟩
      left_inv := fun S => Subtype.ext (he S)
      right_inv := fun S => Subtype.ext (by
        ext i
        rw [Finset.mem_subtype]
        simp [e]
        exact fun _ => i.prop) }
  refine ⟨f, ?_⟩
  intro S T
  change ((S.val.subtype p) ∆ (T.val.subtype p)).card = 1 ↔ (S.val ∆ T.val).card = 1
  rw [← Finset.card_map (f := e) (s := (S.val.subtype p) ∆ (T.val.subtype p))]
  rw [symmDiff, Finset.map_union, Finset.map_sdiff, Finset.map_sdiff, he S, he T, symmDiff]

/-- The median daisy cubes are exactly the simplex graphs. -/
theorem booleanDownsetGraph_median_iff_exists_simplexGraph {α : Type u} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    IsMedianGraph (booleanDownsetGraph D) ↔
      ∃ (V : Type u) (_ : DecidableEq V) (G : SimpleGraph V),
        Nonempty (booleanDownsetGraph D ≃g simplexGraph G) := by
  constructor
  · intro h
    exact ⟨_, inferInstance, supportedFaceGraph D,
      ⟨booleanDownsetGraph_iso_simplexGraph hD hne ((booleanDownsetGraph_isMedianGraph_iff hD hne).mp h)⟩⟩
  · rintro ⟨V, _, G, ⟨e⟩⟩
    exact (simplexGraph_isMedianGraph G).of_iso e.symm

end DaisyRips
