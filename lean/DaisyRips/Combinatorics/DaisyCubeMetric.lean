/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Core
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.InformationTheory.Hamming

open Finset SimpleGraph
open scoped symmDiff

namespace DaisyRips

/-- A finite downset is the union of the subset intervals below its maximal faces. -/
theorem mem_downClosed_iff_subset_maximal {α : Type*} [Fintype α] [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (S : Finset α) :
    S ∈ D ↔ ∃ T ∈ D, S ⊆ T ∧ ∀ U ∈ D, T ⊆ U → U = T := by
  classical
  constructor
  · intro hS
    let upper := D.toFinset.filter (S ⊆ ·)
    have hupper : upper.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hS, le_rfl⟩⟩
    obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image upper Finset.card hupper
    obtain ⟨hTD, hST⟩ := Finset.mem_filter.mp hT
    refine ⟨T, Set.mem_toFinset.mp hTD, hST, ?_⟩
    intro U hU hTU
    have hu : U ∈ upper :=
      Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hU, hST.trans hTU⟩
    exact (Finset.eq_of_subset_of_card_le hTU (hmax U hu)).symm
  · rintro ⟨T, hT, hST, _⟩
    exact hD hT hST

/-- The hypercube with vertices labeled by the supports of their binary words. -/
def hypercubeGraph (α : Type*) [DecidableEq α] : SimpleGraph (Finset α) where
  Adj S T := (S ∆ T).card = 1
  symm.symm S T h := by simpa only [symmDiff_comm T S] using h
  loopless.irrefl S h := by simp at h

/-- The induced hypercube graph on a family of supports. -/
def booleanDownsetGraph {α : Type*} [DecidableEq α] (D : Set (Finset α)) : SimpleGraph D :=
  (hypercubeGraph α).induce D

theorem hammingDist_supportBits {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) :
    hammingDist (fun i => (decide (i ∈ S) : Bool)) (fun i => (decide (i ∈ T) : Bool)) =
      (S ∆ T).card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht]

private theorem symmDiff_card_triangle {α : Type*} [DecidableEq α] (S T U : Finset α) :
    (S ∆ U).card ≤ (S ∆ T).card + (T ∆ U).card :=
  (Finset.card_le_card (symmDiff_triangle S T U)).trans (Finset.card_union_le _ _)

private theorem symmDiff_card_eq_sdiff {α : Type*} [DecidableEq α] (S T : Finset α) :
    (S ∆ T).card = (S \ T).card + (T \ S).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun i hS hT => (Finset.mem_sdiff.mp hS).2 (Finset.mem_sdiff.mp hT).1

private theorem symmDiff_card_le_walk_length {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} {A B : D} (w : (booleanDownsetGraph D).Walk A B) :
    (A.val ∆ B.val).card ≤ w.length := by
  induction w with
  | nil => simp
  | @cons S T U hST w ih =>
    have hST' : (S.val ∆ T.val).card = 1 := hST
    have h := symmDiff_card_triangle S.val T.val U.val
    rw [hST'] at h
    simpa only [SimpleGraph.Walk.length_cons, Nat.add_comm] using h.trans (Nat.add_le_add_left ih 1)

private theorem downset_walk_to_subset {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (A B : D) (hBA : B.val ⊆ A.val) :
    ∃ w : (booleanDownsetGraph D).Walk A B, w.length = A.val.card - B.val.card := by
  have hex (m : ℕ) (S : D) (hm : S.val.card = m) (hBS : B.val ⊆ S.val) :
      ∃ w : (booleanDownsetGraph D).Walk S B, w.length = S.val.card - B.val.card := by
    induction m using Nat.strong_induction_on generalizing S with
    | ind m ih =>
      by_cases he : S = B
      · subst S
        exact ⟨.nil, by simp⟩
      have hnot : ¬ S.val ⊆ B.val := fun h =>
        he (Subtype.ext (Finset.Subset.antisymm h hBS))
      obtain ⟨i, hiS, hiB⟩ := Finset.not_subset.mp hnot
      let T : D := ⟨S.val.erase i, hD S.prop (Finset.erase_subset _ _)⟩
      have hBT : B.val ⊆ T.val := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun he => hiB (he ▸ hj), hBS hj⟩
      have hsize : T.val.card = S.val.card - 1 := Finset.card_erase_of_mem hiS
      have hlt : T.val.card < m := hm ▸ Finset.card_erase_lt_of_mem hiS
      obtain ⟨w, hw⟩ := ih _ hlt T rfl hBT
      have hadj : (booleanDownsetGraph D).Adj S T := by
        change (S.val ∆ S.val.erase i).card = 1
        rw [Finset.symmDiff_def, Finset.sdiff_erase_self hiS,
          Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset _ _)]
        simp
      refine ⟨Walk.cons hadj w, ?_⟩
      have hle := Finset.card_le_card hBT
      have hpos : 0 < S.val.card := Finset.card_pos.mpr ⟨i, hiS⟩
      rw [Walk.length_cons, hw, hsize]
      omega
  exact hex A.val.card A rfl hBA

/-- The geodesic deletes the coordinates outside the intersection and then adds
the remaining coordinates of the destination. -/
theorem booleanDownsetGraph_exists_walk_length_eq {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (A B : D) :
    ∃ w : (booleanDownsetGraph D).Walk A B, w.length = (A.val ∆ B.val).card := by
  let I : D := ⟨A.val ∩ B.val, hD A.prop Finset.inter_subset_left⟩
  obtain ⟨p, hp⟩ := downset_walk_to_subset hD A I Finset.inter_subset_left
  obtain ⟨q, hq⟩ := downset_walk_to_subset hD B I Finset.inter_subset_right
  refine ⟨p.append q.reverse, ?_⟩
  rw [Walk.length_append, Walk.length_reverse, hp, hq, symmDiff_card_eq_sdiff]
  have hA : (A.val \ B.val).card = A.val.card - I.val.card := by
    simpa only [I, Finset.inter_comm] using (Finset.card_sdiff (s := B.val) (t := A.val))
  have hB : (B.val \ A.val).card = B.val.card - I.val.card :=
    Finset.card_sdiff
  rw [hA, hB]

theorem booleanDownsetGraph_preconnected {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) : (booleanDownsetGraph D).Preconnected :=
  fun A B => ⟨(booleanDownsetGraph_exists_walk_length_eq hD A B).choose⟩

theorem booleanDownsetGraph_connected {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    (booleanDownsetGraph D).Connected := by
  obtain ⟨A, hA⟩ := hne
  exact { preconnected := booleanDownsetGraph_preconnected hD, nonempty := ⟨⟨A, hA⟩⟩ }

theorem booleanDownsetGraph_edist_eq {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (A B : D) :
    (booleanDownsetGraph D).edist A B = (A.val ∆ B.val).card := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := booleanDownsetGraph_exists_walk_length_eq hD A B
    exact hp ▸ SimpleGraph.edist_le p
  · obtain ⟨p, hp⟩ := (booleanDownsetGraph_preconnected hD A B).exists_walk_length_eq_edist
    rw [← hp]
    exact_mod_cast symmDiff_card_le_walk_length p

theorem booleanDownsetGraph_dist_eq {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (A B : D) :
    (booleanDownsetGraph D).dist A B = (A.val ∆ B.val).card := by
  rw [SimpleGraph.dist, booleanDownsetGraph_edist_eq hD, ENat.toNat_natCast]

/-- Graph isomorphisms preserve extended graph distance, including between distinct components. -/
theorem graphIso_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v) = G.edist u v :=
  e.edist_eq u v

theorem hypercubeGraph_edist_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (hypercubeGraph α).edist A B = (A ∆ B).card := by
  let D : Set (Finset α) := Set.univ
  let e : booleanDownsetGraph D ≃g hypercubeGraph α :=
    SimpleGraph.induceUnivIso (hypercubeGraph α)
  let A' : D := ⟨A, Set.mem_univ _⟩
  let B' : D := ⟨B, Set.mem_univ _⟩
  change (hypercubeGraph α).edist (e A') (e B') = _
  have hD : DownClosed D := by intro S T _ _; exact Set.mem_univ T
  rw [graphIso_edist_eq e, booleanDownsetGraph_edist_eq hD]

/-- The inclusion of a Boolean downset into the hypercube is isometric for graph distance. -/
theorem booleanDownsetGraph_isometric {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (A B : D) :
    (booleanDownsetGraph D).edist A B = (hypercubeGraph α).edist A.val B.val := by
  rw [booleanDownsetGraph_edist_eq hD, hypercubeGraph_edist_eq]

end DaisyRips
