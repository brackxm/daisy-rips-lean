/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.LineStarReplacement

open Finset Set SimpleGraph

namespace DaisyRips

/-- Distinct root stars share at most their common root edge. -/
theorem lineStar_intersection_card_le_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v w : V) (hvw : v≠w) (S : Finset G.edgeSet)
    (hv : (S : Set G.edgeSet)⊆lineGraphStar G v)
    (hw : (S : Set G.edgeSet)⊆lineGraphStar G w) : S.card≤1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  apply Subtype.ext
  exact ((Sym2.mem_and_mem_iff hvw).mp ⟨hv he,hw he⟩).trans
    ((Sym2.mem_and_mem_iff hvw).mp ⟨hv hf,hw hf⟩).symm

/-- At a triangle's root, its other two vertices are the only possible
neighbors supporting a root-star edge in that triangle. -/
theorem rootStarNeighbors_triangle_at_root {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (T : Finset {u // G.Adj a u})
    (hT : ∀ u∈T, (rootStarEdge G a u).1=s(a,b) ∨
      (rootStarEdge G a u).1=s(a,c) ∨ (rootStarEdge G a u).1=s(b,c)) :
    T.card≤2 ∧ (rootStarNeighborGraph G a).IsClique (T : Set {u // G.Adj a u}) := by
  classical
  let ub : {u // G.Adj a u} := ⟨b,hab⟩
  let uc : {u // G.Adj a u} := ⟨c,hac⟩
  have hsub : T⊆{ub,uc} := by
    intro u hu
    have he := hT u hu
    have hchoice : u=ub ∨ u=uc := by
      rcases he with he|he|he
      · exact Or.inl (rootStarEdge_injective G a (Subtype.ext he))
      · exact Or.inr (rootStarEdge_injective G a (Subtype.ext he))
      · have hm : a∈(rootStarEdge G a u).1 := Sym2.mem_mk_left _ _
        rw [he,Sym2.mem_iff] at hm
        exact False.elim (hm.elim hab.ne hac.ne)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hchoice
  constructor
  · exact (Finset.card_le_card hsub).trans (by
      have hne : ub≠uc := by
        intro h
        exact hbc.ne (congrArg Subtype.val h)
      simp [hne])
  · intro u hu w hw huw
    have hu' : u=ub ∨ u=uc := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hsub hu
    have hw' : w=ub ∨ w=uc := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hsub hw
    rcases hu' with rfl|rfl <;> rcases hw' with rfl|rfl
    · exact False.elim (huw rfl)
    · exact hbc
    · exact G.adj_symm hbc
    · exact False.elim (huw rfl)

/-- A root-star simplex meeting a triangle does so along the actual graph
one-skeleton: at most two neighbors, adjacent when both occur. -/
theorem rootStarNeighbors_of_triangle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (T : Finset {u // G.Adj v u})
    (hT : ((T.image (rootStarEdge G v) : Finset G.edgeSet) : Set G.edgeSet)⊆
      lineGraphTriangle G a b c) :
    T.card≤2 ∧ (rootStarNeighborGraph G v).IsClique (T : Set {u // G.Adj v u}) := by
  classical
  have he : ∀ u∈T, (rootStarEdge G v u).1=s(a,b) ∨
      (rootStarEdge G v u).1=s(a,c) ∨ (rootStarEdge G v u).1=s(b,c) := by
    intro u hu
    exact hT (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
  by_cases hEmpty : T=∅
  · subst T
    constructor
    · simp
    · simp
  obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hv : v=a ∨ v=b ∨ v=c := by
    have hm : v∈(rootStarEdge G v u).1 := Sym2.mem_mk_left _ _
    rcases he u hu with h|h|h
    · rw [h,Sym2.mem_iff] at hm
      exact hm.elim Or.inl (fun h => Or.inr (Or.inl h))
    · rw [h,Sym2.mem_iff] at hm
      exact hm.elim Or.inl (fun h => Or.inr (Or.inr h))
    · rw [h,Sym2.mem_iff] at hm
      exact Or.inr hm
  rcases hv with hva|hvb|hvc
  · subst v
    exact rootStarNeighbors_triangle_at_root G a b c hab hac hbc T he
  · subst v
    apply rootStarNeighbors_triangle_at_root G b a c (G.adj_symm hab) hbc hac T
    intro u hu
    rcases he u hu with h|h|h
    · exact Or.inl (h.trans Sym2.eq_swap)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · subst v
    apply rootStarNeighbors_triangle_at_root G c a b (G.adj_symm hac) (G.adj_symm hbc) hab T
    intro u hu
    rcases he u hu with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (h.trans Sym2.eq_swap)
    · exact Or.inr (Or.inl (h.trans Sym2.eq_swap))

end DaisyRips
