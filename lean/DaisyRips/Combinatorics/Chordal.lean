/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.Milestone
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic

open Finset Set
open SimpleGraph
open scoped Fin.NatCast

namespace DaisyRips

private theorem fin_two {n : ℕ} [NeZero n] : (2 : Fin n) = 1 + 1 := by
  apply Fin.ext
  simp [Fin.val_add]

private theorem fin_three {n : ℕ} [NeZero n] : (3 : Fin n) = 1 + 2 := by
  apply Fin.ext
  simp [Fin.val_add]


/-- A graph is chordal when it has no induced cycle on at least four vertices.

Mathlib currently has no bundled chordal-graph predicate, so we use the
standard forbidden-induced-cycle definition.  `G₁ ⊴ G₂` means that `G₁`
occurs as an induced subgraph of `G₂`. -/
def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ¬ (SimpleGraph.cycleGraph n ⊴ G)

/-- In a cycle on at least four vertices, the predecessor and successor of a
vertex are distinct. -/
theorem cycleGraph_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    v - 1 ≠ v + 1 := by
  let : NeZero n := ⟨by omega⟩
  intro h
  have hzero : (2 : Fin n) = 0 := by
    calc
      (2 : Fin n) = (v + 1) - (v - 1) := by rw [fin_two]; abel
      _ = 0 := by rw [h]; simp
  have hval := congrArg Fin.val hzero
  have h2lt : 2 < n := by omega
  simp [Nat.mod_eq_of_lt h2lt] at hval

/-- In a cycle on at least four vertices, the predecessor and successor of a
vertex are not adjacent.  This is the local fact which makes a minimum vertex
of an induced cycle contradict a perfect-elimination order. -/
theorem cycleGraph_sub_one_not_adj_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    ¬ (SimpleGraph.cycleGraph n).Adj (v - 1) (v + 1) := by
  let : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  intro h
  rcases h with h | h
  · have hfin : (v - 1 - (v + 1) : Fin n) = 1 := Fin.ext (by simpa [Fin.val_natCast, Nat.mod_eq_of_lt (show 1 < n by omega)] using h)
    have hneg : -(2 : Fin n) = 1 := by
      calc
        -(2 : Fin n) = v - 1 - (v + 1) := by rw [fin_two]; abel
        _ = 1 := hfin
    have hzero : (3 : Fin n) = 0 := by
      have h' := congrArg (fun z : Fin n => z + 2) hneg
      have hz : (0 : Fin n) = 3 := by
        convert h' using 1
        · abel
        · exact fin_three
      exact hz.symm
    have hval := congrArg Fin.val hzero
    have h3lt : 3 < n := by omega
    simp [Nat.mod_eq_of_lt h3lt] at hval
  · have hfin : (v + 1 - (v - 1) : Fin n) = 1 := Fin.ext (by simpa [Fin.val_natCast, Nat.mod_eq_of_lt (show 1 < n by omega)] using h)
    have htwo : (2 : Fin n) = 1 := by
      calc
        (2 : Fin n) = v + 1 - (v - 1) := by rw [fin_two]; abel
        _ = 1 := hfin
    have hval := congrArg Fin.val htwo
    have h2lt : 2 < n := by omega
    have h1lt : 1 < n := by omega
    simp [Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt h1lt] at hval

/-- The two canonical neighbors of a vertex in a cycle are indeed adjacent to
that vertex. -/
theorem cycleGraph_adj_sub_one_and_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj v (v - 1) ∧
      (SimpleGraph.cycleGraph n).Adj v (v + 1) := by
  let : NeZero n := ⟨by omega⟩
  constructor
  · rw [SimpleGraph.cycleGraph_adj']
    left
    have h : (v - (v - 1) : Fin n) = 1 := by abel
    simp [h, Nat.mod_eq_of_lt (show 1 < n by omega)]
  · rw [SimpleGraph.cycleGraph_adj']
    right
    have h : (v + 1 - v : Fin n) = 1 := by abel
    simp [h, Nat.mod_eq_of_lt (show 1 < n by omega)]

/-- A perfect-elimination rank rules out induced cycles of length at least four.

This proves, from first principles, the standard implication
"perfect-elimination ordering => chordal" in exactly the form needed by the
Daisy/Rips argument. -/
theorem HasPerfectEliminationRank.isChordal
    {V : Type*} {G : SimpleGraph V}
    (hpeo : HasPerfectEliminationRank G) :
    IsChordal G := by
  rcases hpeo with ⟨r, hrinj, helim⟩
  intro n hn hind
  rcases hind with ⟨f⟩

  have hnpos : 0 < n := by omega
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  obtain ⟨v, hvmin⟩ := Finite.exists_min (fun i : Fin n => r (f i))

  let x : Fin n := v - 1
  let y : Fin n := v + 1

  have hvx : (SimpleGraph.cycleGraph n).Adj v x := by
    dsimp [x]
    exact (cycleGraph_adj_sub_one_and_add_one hn v).1
  have hvy : (SimpleGraph.cycleGraph n).Adj v y := by
    dsimp [y]
    exact (cycleGraph_adj_sub_one_and_add_one hn v).2
  have hxy_ne : x ≠ y := by
    dsimp [x, y]
    exact cycleGraph_sub_one_ne_add_one hn v
  have hxy_not : ¬ (SimpleGraph.cycleGraph n).Adj x y := by
    dsimp [x, y]
    exact cycleGraph_sub_one_not_adj_add_one hn v

  have hGvx : G.Adj (f v) (f x) := f.map_adj_iff.mpr hvx
  have hGvy : G.Adj (f v) (f y) := f.map_adj_iff.mpr hvy

  have hvx_ne : v ≠ x := hvx.ne
  have hvy_ne : v ≠ y := hvy.ne
  have hrvx_ne : r (f v) ≠ r (f x) := by
    intro h
    have hfx : f v = f x := hrinj h
    exact hvx_ne (f.injective hfx)
  have hrvy_ne : r (f v) ≠ r (f y) := by
    intro h
    have hfy : f v = f y := hrinj h
    exact hvy_ne (f.injective hfy)

  have hrvx : r (f v) < r (f x) :=
    lt_of_le_of_ne (hvmin x) hrvx_ne
  have hrvy : r (f v) < r (f y) :=
    lt_of_le_of_ne (hvmin y) hrvy_ne
  have hfxy_ne : f x ≠ f y := f.injective.ne hxy_ne

  have hGxy : G.Adj (f x) (f y) :=
    helim hGvx hGvy hrvx hrvy hfxy_ne
  exact hxy_not (f.map_adj_iff.mp hGxy)

/-- Every finite split graph is chordal, now in the standard induced-cycle
sense rather than merely by carrying a perfect-elimination certificate. -/
theorem IsSplit.isChordal {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : IsSplit G) :
    IsChordal G :=
  h.hasPerfectEliminationRank.isChordal

/-- The auxiliary graph of a finite Boolean downset is chordal. -/
theorem auxGraph_isChordal
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) :
    IsChordal (auxGraph D S) :=
  (auxGraph_hasPerfectEliminationRank hdown hS).isChordal

/-- The support-restricted auxiliary graph is connected and chordal at every
non-base step.  These are precisely the graph hypotheses in the
Goyal--Shukla--Singh chordal line-graph theorem. -/
theorem activeAuxGraph_connected_and_chordal
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty) :
    (activeAuxGraph D S).Connected ∧ IsChordal (activeAuxGraph D S) := by
  refine ⟨activeAuxGraph_connected_of_base_nonempty hSnonempty, ?_⟩
  exact (activeAuxGraph_hasPerfectEliminationRank hdown hS).isChordal

/-- Upgrade the local certificate with a formally proved standard chordality
statement. -/
structure ChordalEarlierLinkCertificate
    {α : Type*} [LinearOrder α] [Fintype α]
    (D : Set (Finset α)) (S : Finset α) extends EarlierLinkCertificate D S where
  rootChordal : IsChordal (activeAuxGraph D S)

/-- Every nonempty downset vertex now comes with all graph-theoretic hypotheses
of Theorem 3.5 of Goyal--Shukla--Singh, plus the already established complex
isomorphism identifying its earlier Rips link. -/
noncomputable def chordalEarlierLinkCertificate
    {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} {S : Finset α}
    (hdown : DownClosed D) (hS : S ∈ D) (hSnonempty : S.Nonempty) :
    ChordalEarlierLinkCertificate D S where
  toEarlierLinkCertificate := earlierLinkCertificate hdown hS hSnonempty
  rootChordal := (activeAuxGraph_hasPerfectEliminationRank hdown hS).isChordal

end DaisyRips
