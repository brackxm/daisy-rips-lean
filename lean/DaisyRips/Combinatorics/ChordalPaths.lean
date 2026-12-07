/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ChordalCycle
import Mathlib.Combinatorics.SimpleGraph.Metric

open SimpleGraph

namespace DaisyRips

/-- An ambient edge between increasing indices of a shortest walk must join
consecutive indices. Otherwise taking that edge shortens the actual walk. -/
private theorem shortestWalk_adjacent_indices {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hij : i < j)
    (h : G.Adj (p.getVert i) (p.getVert j)) : j = i + 1 := by
  let q : G.Walk u v := (p.take i).append (h.toWalk.append (p.drop j))
  have ht : (p.take i).length = i := by
    rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hi]
  have hq : q.length = i + (1 + (p.length - j)) := by
    simp only [q, SimpleGraph.Walk.length_append, ht,
      SimpleGraph.Adj.length_toWalk, SimpleGraph.Walk.drop_length]
  have hd := SimpleGraph.dist_le q
  rw [← hp, hq] at hd
  omega

/-- Every actual shortest walk is chordless, without a separate path or
chordality hypothesis. The proof constructs the forbidden shortcut itself. -/
theorem shortestWalk_isChordless {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) : p.IsChordless := by
  apply SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy hxy
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
  have hforward (a b : ℕ) (ha : a ≤ p.length) (hb : b ≤ p.length)
      (hab : a < b) (hedge : G.Adj (p.getVert a) (p.getVert b)) :
      s(p.getVert a, p.getVert b) ∈ p.edges := by
    have hnext : b = a + 1 := shortestWalk_adjacent_indices hp ha hb hab hedge
    apply (p.mk_mem_edges_iff_exists).mpr
    refine ⟨a, by omega, ?_⟩
    rw [hnext]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hforward i j hi hj hij hxy
  · subst j
    exact False.elim (hxy.ne rfl)
  · simpa only [Sym2.eq_swap] using hforward j i hj hi hij hxy.symm

/-- Reachable endpoints admit an actual chordless path, chosen with minimum
length. Finiteness of the ambient vertex type is not required. -/
theorem exists_chordlessPath_of_reachable {V : Type*} {G : SimpleGraph V}
    {u v : V} (h : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.IsChordless ∧ p.length = G.dist u v := by
  obtain ⟨p, hpath, hlength⟩ := h.exists_path_of_dist
  exact ⟨p, hpath, shortestWalk_isChordless hlength, hlength⟩

/-- An induced embedding preserves chordlessness of an actual walk. An
arbitrary homomorphism is insufficient because it need not reflect chords. -/
theorem chordlessWalk_map_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ↪g H) {u v : V} {p : G.Walk u v}
    (hp : p.IsChordless) : (p.map e.toHom).IsChordless := by
  apply SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy hxy
  rw [SimpleGraph.Walk.support_map] at hx hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  have hab : G.Adj a b := e.map_adj_iff.mp hxy
  have hedge : s(a, b) ∈ p.edges := hp.mem_edges ha hb hab
  rw [SimpleGraph.Walk.edges_map]
  exact List.mem_map.mpr ⟨s(a, b), hedge, rfl⟩

/-- A chordless walk in a vertex-induced subgraph stays chordless in the
ambient graph. It is not asserted to remain shortest in the ambient graph. -/
theorem chordlessWalk_induce_to_ambient {V : Type*} {G : SimpleGraph V}
    (S : Set V) {u v : S} {p : (G.induce S).Walk u v}
    (hp : p.IsChordless) :
    (p.map (SimpleGraph.Embedding.induce S).toHom).IsChordless :=
  chordlessWalk_map_embedding (SimpleGraph.Embedding.induce S) hp

end DaisyRips
