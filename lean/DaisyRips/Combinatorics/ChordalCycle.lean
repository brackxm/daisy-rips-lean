/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Chordal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Data.Fin.Basic

open SimpleGraph
open scoped Fin.NatCast

namespace DaisyRips

/-- The two modular neighbors are exactly the neighbors of a cycle vertex.
The length bound is deliberately the same one used by `IsChordal`. -/
private theorem cycle_adj_iff_pred_succ {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  have hOne : (1 : Fin n).val = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
  constructor
  · intro h
    rcases cycleGraph_adj'.mp h with h | h
    · left
      have hd : i - j = (1 : Fin n) := Fin.ext (by simpa only [hOne] using h)
      calc
        j = i - (i - j) := by abel
        _ = i - 1 := by rw [hd]
    · right
      have hd : j - i = (1 : Fin n) := Fin.ext (by simpa only [hOne] using h)
      calc
        j = (j - i) + i := by abel
        _ = i + 1 := by rw [hd]; abel
  · rintro (rfl | rfl)
    · exact (cycleGraph_adj_sub_one_and_add_one hn i).1
    · exact (cycleGraph_adj_sub_one_and_add_one hn i).2

/-- A chordless actual closed cycle gives an adjacency-reflecting embedding
of the canonical cycle graph. Its function is the actual walk enumeration;
no induced-cycle or chordal-elimination premise is assumed. -/
noncomputable def chordlessCycleEmbedding {V : Type*} {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) (hc : p.IsChordless)
    (hlen : 4 ≤ p.length) : cycleGraph p.length ↪g G := by
  classical
  letI : NeZero p.length := ⟨by omega⟩
  let f : Fin p.length → V := fun i => p.getVert i.val
  have hOne : (1 : Fin p.length).val = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < p.length by omega)]
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn'
      (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) hij
  have hsucc (i : Fin p.length) : f (i + 1) = p.getVert (i.val + 1) := by
    by_cases hi : i.val + 1 < p.length
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, hOne, Nat.mod_eq_of_lt hi]
      change p.getVert (i + 1).val = p.getVert (i.val + 1)
      rw [hval]
    · have hi' : i.val + 1 = p.length := by omega
      have hval : (i + 1).val = 0 := by
        rw [Fin.val_add, hOne, hi', Nat.mod_self]
      change p.getVert (i + 1).val = p.getVert (i.val + 1)
      rw [hval, hi', p.getVert_zero, p.getVert_length]
  have hpred (i : Fin p.length) (hi : i ≠ 0) :
      f (i - 1) = p.getVert (i.val - 1) := by
    change p.getVert (i - 1).val = p.getVert (i.val - 1)
    rw [Fin.val_sub_one_of_ne_zero hi]
  have hpred_zero : f ((0 : Fin p.length) - 1) = p.penultimate := by
    have hval : ((0 : Fin p.length) - 1).val = p.length - 1 := by
      rw [Fin.val_sub]
      simp only [Fin.val_zero, hOne, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    change p.getVert ((0 : Fin p.length) - 1).val = p.getVert (p.length - 1)
    rw [hval]
  have hneighbors (i : Fin p.length) :
      p.toSubgraph.neighborSet (f i) = {f (i - 1), f (i + 1)} := by
    by_cases hi : i = 0
    · subst i
      calc
        p.toSubgraph.neighborSet (f 0) = {p.snd, p.penultimate} := by
          simpa only [f, Fin.val_zero, p.getVert_zero] using
            hp.neighborSet_toSubgraph_endpoint
        _ = {f ((0 : Fin p.length) - 1), f ((0 : Fin p.length) + 1)} := by
          rw [hpred_zero, hsucc]
          simp [SimpleGraph.Walk.snd, Set.pair_comm]
    · have hi' : i.val ≠ 0 := by
        intro h
        apply hi
        exact Fin.ext h
      calc
        p.toSubgraph.neighborSet (f i) =
            {p.getVert (i.val - 1), p.getVert (i.val + 1)} :=
          hp.neighborSet_toSubgraph_internal hi' i.isLt
        _ = {f (i - 1), f (i + 1)} := by rw [hpred i hi, hsucc i]
  have hadj (i j : Fin p.length) :
      G.Adj (f i) (f j) ↔ (cycleGraph p.length).Adj i j := by
    rw [cycle_adj_iff_pred_succ hlen]
    constructor
    · intro h
      have hedge : s(f i, f j) ∈ p.edges :=
        hc.mem_edges (p.getVert_mem_support i.val) (p.getVert_mem_support j.val) h
      have hs : p.toSubgraph.Adj (f i) (f j) :=
        (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges).mpr hedge
      have hm : f j ∈ p.toSubgraph.neighborSet (f i) := hs
      rw [hneighbors i] at hm
      have heq : f j = f (i - 1) ∨ f j = f (i + 1) := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
      exact heq.imp (fun h => hinj h) (fun h => hinj h)
    · rintro (rfl | rfl)
      · have hm : f (i - 1) ∈ p.toSubgraph.neighborSet (f i) := by
          rw [hneighbors i]
          simp
        exact p.toSubgraph.adj_sub hm
      · have hm : f (i + 1) ∈ p.toSubgraph.neighborSet (f i) := by
          rw [hneighbors i]
          simp
        exact p.toSubgraph.adj_sub hm
  exact { toFun := f, inj' := hinj, map_rel_iff' := by intro i j; exact hadj i j }

/-- The forbidden induced-cycle statement required by `IsChordal`, obtained
from a genuine chordless closed walk rather than an ordinary cycle copy. -/
theorem chordlessCycle_isIndContained {V : Type*} {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) (hc : p.IsChordless)
    (hlen : 4 ≤ p.length) : cycleGraph p.length ⊴ G :=
  (chordlessCycleEmbedding hp hc hlen).isIndContained

/-- Chordality pulls back along an actual induced graph embedding. -/
theorem IsChordal.of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsChordal G) (e : H ↪g G) : IsChordal H := by
  intro n hn hcycle
  exact hG n hn (hcycle.trans e.isIndContained)

/-- The forbidden-induced-cycle definition is hereditary under vertex-induced
subgraphs. Arbitrary edge deletion is intentionally not asserted. -/
theorem IsChordal.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsChordal G) (S : Set V) : IsChordal (G.induce S) :=
  hG.of_embedding (SimpleGraph.Embedding.induce S)

end DaisyRips
