/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

open Finset Set
open SimpleGraph

open scoped symmDiff

namespace DaisyRips

/-- A family of finite sets is downward closed if every subset of a member
is again a member. -/
def DownClosed {α : Type*} (D : Set (Finset α)) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ∈ D → B ⊆ A → B ∈ D

/--
The auxiliary graph used for the link of `S`.

`none` is the extra `*` vertex.  A vertex `some i` records coordinate `i`.

* `* -- i` is an edge iff `i ∈ S`.
* `i -- j` is an edge iff the two-coordinate flip is an allowed earlier
  member of the downset.  "Earlier" for binary order is encoded by
  `max i j ∈ S`: the highest changed bit is changed from 1 to 0.
-/
def auxAdj {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    Option α → Option α → Prop
  | none, none => False
  | none, some i => i ∈ S
  | some i, none => i ∈ S
  | some i, some j =>
      i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D

/-- The auxiliary graph associated to `D` and `S`. -/
def auxGraph {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : Finset α) :
    SimpleGraph (Option α) where
  Adj := auxAdj D S
  symm := ⟨by
    intro a b h
    cases a with
    | none =>
        cases b with
        | none =>
            change False at h ⊢
            exact h
        | some j =>
            change j ∈ S at h ⊢
            exact h
    | some i =>
        cases b with
        | none =>
            change i ∈ S at h ⊢
            exact h
        | some j =>
            change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at h
            change j ≠ i ∧ max j i ∈ S ∧ (S ∆ {j, i}) ∈ D
            rcases h with ⟨hij, hm, hD⟩
            refine ⟨hij.symm, ?_, ?_⟩
            · simpa [max_comm] using hm
            · simpa [Finset.pair_comm] using hD
  ⟩
  loopless := ⟨by
    intro a
    cases a with
    | none =>
        simp [auxAdj]
    | some i =>
        simp [auxAdj]

  ⟩

/-- The clique side of the split partition: `*` together with the elements of `S`. -/
def coreSet {α : Type*} (S : Finset α) : Set (Option α) :=
  {x | match x with
    | none => True
    | some i => i ∈ S}

/-- A graph is split if its vertices can be partitioned into a clique
and an independent set.  Giving the clique is enough; its complement
is the independent side. -/
def IsSplit {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ C : Set V, G.IsClique C ∧ G.IsIndepSet Cᶜ

/--
The key local lemma in the daisy-cube / Rips argument.

For a downward-closed family `D` and `S ∈ D`, the auxiliary graph
whose line graph models the earlier scale-2 link of `S` is a split graph.

The clique is `none :: S`; every coordinate outside `S` belongs to the
independent side.
-/
theorem auxGraph_isSplit {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    IsSplit (auxGraph D S) := by
  refine ⟨coreSet S, ?_, ?_⟩

  · -- The core is a clique.
    intro x hx y hy hxy
    cases x with
    | none =>
        cases y with
        | none =>
            exact (hxy rfl).elim
        | some j =>
            change j ∈ S
            exact hy
    | some i =>
        cases y with
        | none =>
            change i ∈ S
            exact hx
        | some j =>
            have hi : i ∈ S := by
              exact hx
            have hj : j ∈ S := by
              exact hy

            have hij : i ≠ j := by
              intro hij
              apply hxy
              simp [hij]

            have hmax : max i j ∈ S := by
              rcases le_total i j with hij_le | hji_le
              · simpa [max_eq_right hij_le] using hj
              · simpa [max_eq_left hji_le] using hi

            have hpair : ({i, j} : Finset α) ⊆ S := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact hi
              · exact hj

            have hsub : S ∆ {i, j} ⊆ S := by
              intro k hk
              rw [Finset.mem_symmDiff] at hk
              rcases hk with hk | hk
              · exact hk.1
              · exact (hk.2 (hpair hk.1)).elim

            change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D
            exact ⟨hij, hmax, hdown hS hsub⟩

  · -- The complement of the core is independent.
    intro x hx y hy _hxy hadj
    cases x with
    | none =>
        exact hx True.intro
    | some i =>
        cases y with
        | none =>
            exact hy True.intro
        | some j =>
            have hi : i ∉ S := by
              exact hx
            have hj : j ∉ S := by
              exact hy

            change i ≠ j ∧ max i j ∈ S ∧ (S ∆ {i, j}) ∈ D at hadj
            have hm : max i j ∈ S := hadj.2.1

            rcases le_total i j with hij_le | hji_le
            · exact hj (by simpa [max_eq_right hij_le] using hm)
            · exact hi (by simpa [max_eq_left hji_le] using hm)

end DaisyRips
