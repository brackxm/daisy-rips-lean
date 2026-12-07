/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.GraphCounts
import DaisyRips.Topology.SubdivisionBouquet

open Finset Set SimpleGraph
open scoped Classical

namespace DaisyRips

/-- The actual midpoint slots not incident to the pivot are in bijection
with the unordered edges of the graph after deleting that pivot. -/
theorem subdivisionNonstarEdges_card_eq_graphEdgeCount
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    (subdivisionNonstarEdges G r).card = graphEdgeCount (G.induce {x | x ≠ r}) := by
  classical
  have hset : (↑(Finset.univ.erase r) : Set V) = {x | x ≠ r} := by
    ext x
    simp
  have hbij : (subdivisionNonstarEdges G r).card =
      (G.edgeFinset.filter (fun e => e.toFinset ⊆ Finset.univ.erase r)).card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      apply Finset.mem_filter.mpr
      refine ⟨mem_edgeFinset.mpr e.property, ?_⟩
      intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ x⟩
      intro hxr
      have hr : r ∈ e.val := by
        rw [← hxr]
        exact Sym2.mem_toFinset.mp hx
      exact (mem_subdivisionNonstarEdges G r e).mp he hr
    · intro e he f hf h
      exact Subtype.ext h
    · intro e he
      have hfilter := Finset.mem_filter.mp he
      let e' : G.edgeSet := ⟨e, mem_edgeFinset.mp hfilter.1⟩
      refine ⟨e', ?_, rfl⟩
      apply (mem_subdivisionNonstarEdges G r e').mpr
      intro hr
      have hmem : r ∈ e.toFinset := Sym2.mem_toFinset.mpr hr
      have := hfilter.2 hmem
      exact (Finset.mem_erase.mp this).1 rfl
  rw [hbij, G.card_filter_edgeFinset_toFinset_subset, ← graphEdgeCount_eq_card]
  change Nat.card (G.induce (↑(Finset.univ.erase r) : Set V)).edgeSet =
    Nat.card (G.induce {x | x ≠ r}).edgeSet
  rw [hset]

/-- In a complete root graph, each nonstar slot yields one circle, and the
number of those actual slots is choose(|V|-1,2). -/
theorem subdivisionNonstarEdges_card_of_complete
    {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V)
    (hcl : G.IsClique (Set.univ : Set V)) :
    (subdivisionNonstarEdges G r).card = (Fintype.card V - 1).choose 2 := by
  classical
  have htop : G.induce {x | x ≠ r} = ⊤ := by
    ext x y
    change G.Adj x.val y.val ↔ x ≠ y
    constructor
    · intro h he
      exact h.ne (congrArg Subtype.val he)
    · intro h
      exact hcl trivial trivial (fun he => h (Subtype.ext he))
  have hcard : Fintype.card {x : V // x ≠ r} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun x : V => x = r), Fintype.card_subtype_eq]
  rw [subdivisionNonstarEdges_card_eq_graphEdgeCount, ← graphCliqueCount_two,
    htop, graphCliqueCount_top]
  rw [← Nat.card_eq_fintype_card]
  change (Nat.card {x : V // x ≠ r}).choose 2 = _
  rw [Nat.card_eq_fintype_card, hcard]

end DaisyRips
