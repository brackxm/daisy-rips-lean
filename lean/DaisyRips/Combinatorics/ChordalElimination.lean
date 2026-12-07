/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ChordalSeparators
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Lattice

open SimpleGraph

universe u

namespace DaisyRips

/-- A simplicial vertex has a clique as its entire actual neighborhood. -/
def IsSimplicialVertex {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.neighborSet v)

theorem isSimplicialVertex_of_complete {V : Type*} {G : SimpleGraph V}
    (hG : G = ⊤) (v : V) : IsSimplicialVertex G v := by
  subst G
  intro x _ y _ hxy
  exact hxy

/-- Every noncomplete graph has a pair of distinct nonadjacent vertices. -/
theorem exists_nonadjacent_of_ne_complete {V : Type*} {G : SimpleGraph V}
    (hG : G ≠ ⊤) : ∃ a b, a ≠ b ∧ ¬ G.Adj a b := by
  classical
  by_contra h
  apply hG
  ext a b
  change G.Adj a b ↔ a ≠ b
  constructor
  · exact fun hab => hab.ne
  · intro hab
    by_contra hnot
    exact h ⟨a, b, hab, hnot⟩

/-- Deleting every vertex except two distinct nonneighbors really separates
those endpoints. This does not require finiteness. -/
theorem exists_vertexSeparator {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hnot : ¬ G.Adj a b) : ∃ S, IsVertexSeparator G S a b := by
  classical
  let S : Set V := ({a, b} : Set V)ᶜ
  refine ⟨S, by simp [S], by simp [S], ?_⟩
  rintro ⟨p, hp⟩
  have hallowed : ∀ x ∈ p.support, x ∈ ({a, b} : Set V) := by
    intro x hx
    simpa only [S, Set.mem_compl_iff, not_not] using hp x hx
  have hstep : ∀ ⦃x y : V⦄, x ∈ ({a} : Set V) → y ∈ ({a, b} : Set V) →
      G.Adj x y → y ∈ ({a} : Set V) := by
    intro x y hx hy hxy
    have hx' : x = a := hx
    subst x
    rcases hy with hy | hy
    · exact hy
    · have hy' : y = b := hy
      subst y
      exact False.elim (hnot hxy)
  have hb : b ∈ ({a} : Set V) :=
    walk_end_mem_of_adj_closed_on {a} {a, b} hstep p hallowed rfl
  exact hab hb.symm

/-- Minimum finite cardinality supplies genuine inclusion-minimality of the
actual separator predicate, rather than adding minimal separators as a premise. -/
theorem exists_minimalVertexSeparator {V : Type*} [Finite V]
    {G : SimpleGraph V} {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    ∃ S, Minimal (fun T => IsVertexSeparator G T a b) S := by
  classical
  obtain ⟨S, hS⟩ := exists_minimalFor_of_wellFoundedLT
    (fun T : Set V => IsVertexSeparator G T a b) Set.ncard
    (exists_vertexSeparator hab hnot)
  refine ⟨S, hS.minimal_of_strictMonoOn ?_⟩
  intro A _ B _ hAB
  exact Set.ncard_lt_ncard hAB

/-- A simplicial vertex of an induced graph is simplicial in the ambient
graph when its entire actual neighborhood stays in the induced vertex set. -/
theorem isSimplicialVertex_of_neighbor_subset {V : Type*} {G : SimpleGraph V}
    (U : Set V) {v : V} (hv : v ∈ U)
    (hN : ∀ x, G.Adj v x → x ∈ U)
    (hs : IsSimplicialVertex (G.induce U) ⟨v, hv⟩) : IsSimplicialVertex G v := by
  intro x hx y hy hxy
  have hxU := hN x hx
  have hyU := hN y hy
  exact hs (show (G.induce U).Adj ⟨v, hv⟩ ⟨x, hxU⟩ from hx)
    (show (G.induce U).Adj ⟨v, hv⟩ ⟨y, hyU⟩ from hy)
    (fun h => hxy (congrArg Subtype.val h))

/-- The two-simplicial alternative on a smaller graph lets us avoid any
proper clique. It is an induction helper, not an extra final hypothesis. -/
private theorem simplicial_outside_clique_of_alternative {V : Type*}
    {G : SimpleGraph V}
    (hD : G = ⊤ ∨ ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
      IsSimplicialVertex G x ∧ IsSimplicialVertex G y)
    (C : Set V) (hC : G.IsClique C) (hproper : ∃ x, x ∉ C) :
    ∃ x, x ∉ C ∧ IsSimplicialVertex G x := by
  rcases hD with hcomplete | ⟨x, y, hxy, hnot, hx, hy⟩
  · obtain ⟨x, hx⟩ := hproper
    exact ⟨x, hx, isSimplicialVertex_of_complete hcomplete x⟩
  · by_cases hxC : x ∈ C
    · have hyC : y ∉ C := fun hyC => hnot (hC hxC hyC hxy)
      exact ⟨y, hyC, hy⟩
    · exact ⟨x, hxC, hx⟩

/-- Dirac's alternative, proved by strong induction on the number of actual
vertices. The separator used in the induction is constructed above. -/
private theorem chordal_dirac_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsChordal G →
      G = ⊤ ∨ ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
        IsSimplicialVertex G x ∧ IsSimplicialVertex G y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG
    classical
    by_cases hcomplete : G = ⊤
    · exact Or.inl hcomplete
    obtain ⟨a, b, hab, hnot⟩ := exists_nonadjacent_of_ne_complete hcomplete
    obtain ⟨S, hmin⟩ := exists_minimalVertexSeparator hab hnot
    have hsep : IsVertexSeparator G S a b := hmin.prop
    have hSC : G.IsClique S := hG.minimalSeparator_isClique hmin
    have hchild (U : Set V) (hU : ∃ x, x ∉ U) :
        G.induce U = ⊤ ∨ ∃ x y : U, x ≠ y ∧ ¬ (G.induce U).Adj x y ∧
          IsSimplicialVertex (G.induce U) x ∧ IsSimplicialVertex (G.induce U) y := by
      obtain ⟨x, hx⟩ := hU
      have hlt : Fintype.card U < n := by
        have hlt' := Fintype.card_subtype_lt (p := fun y : V => y ∈ U) hx
        change Fintype.card U < Fintype.card V at hlt'
        omega
      exact ih (Fintype.card U) hlt U (G.induce U) rfl (hG.induce U)
    have hchoose (c d : V) (hc : c ∉ S) (hd : d ∉ S)
        (hcd : ¬ ReachableAvoiding G S c d) :
        ∃ v, ReachableAvoiding G S c v ∧ IsSimplicialVertex G v := by
      let U : Set V := S ∪ {x | ReachableAvoiding G S c x}
      have hdU : d ∉ U := by
        intro h
        rcases h with h | h
        · exact hd h
        · exact hcd h
      have hDU := hchild U ⟨d, hdU⟩
      let C : Set U := {x | x.val ∈ S}
      have hC : (G.induce U).IsClique C := by
        intro x hx y hy hxy
        exact hSC hx hy (fun h => hxy (Subtype.ext h))
      have hproperC : ∃ x : U, x ∉ C :=
        ⟨⟨c, Or.inr (ReachableAvoiding.refl hc)⟩, hc⟩
      obtain ⟨x, hxNotC, hxSimp⟩ :=
        simplicial_outside_clique_of_alternative hDU C hC hproperC
      have hxNotS : x.val ∉ S := hxNotC
      have hxRegion : ReachableAvoiding G S c x.val :=
        x.property.resolve_left hxNotS
      have hN : ∀ y, G.Adj x.val y → y ∈ U := by
        intro y hxy
        by_cases hyS : y ∈ S
        · exact Or.inl hyS
        · exact Or.inr (hxRegion.extend hxy hyS)
      exact ⟨x.val, hxRegion,
        isSimplicialVertex_of_neighbor_subset U x.property hN hxSimp⟩
    obtain ⟨x, hxRegion, hxSimp⟩ := hchoose a b hsep.1 hsep.2.1 hsep.2.2
    have hreverse : ¬ ReachableAvoiding G S b a := fun h => hsep.2.2 h.symm
    obtain ⟨y, hyRegion, hySimp⟩ := hchoose b a hsep.2.1 hsep.1 hreverse
    have hxy : x ≠ y := by
      intro h
      subst y
      exact hsep.2.2 (hxRegion.trans hyRegion.symm)
    exact Or.inr ⟨x, y, hxy,
      avoidingRegions_not_adj hsep.2.2 hxRegion hyRegion, hxSimp, hySimp⟩

/-- A finite chordal graph is complete or has two distinct nonadjacent
simplicial vertices. No elimination-order or separator-clique assumption is
used. -/
theorem IsChordal.complete_or_two_nonadjacent_simplicial {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : IsChordal G) :
    G = ⊤ ∨ ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
      IsSimplicialVertex G x ∧ IsSimplicialVertex G y := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact chordal_dirac_aux (Fintype.card V) V G rfl hG

/-- Every nonempty finite chordal graph has an actual simplicial vertex. -/
theorem IsChordal.exists_simplicialVertex {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsChordal G) : ∃ v, IsSimplicialVertex G v := by
  rcases hG.complete_or_two_nonadjacent_simplicial with hcomplete |
    ⟨x, y, _, _, hx, _⟩
  · exact ⟨Classical.choice inferInstance,
      isSimplicialVertex_of_complete hcomplete _⟩
  · exact ⟨x, hx⟩

/-- Prepending a genuinely simplicial vertex to a rank on its deletion gives
an injective natural-number elimination rank of the original graph. -/
theorem hasPerfectEliminationRank_of_simplicial_delete {V : Type*}
    {G : SimpleGraph V} {v : V} (hv : IsSimplicialVertex G v)
    (hdel : HasPerfectEliminationRank (G.induce {x | x ≠ v})) :
    HasPerfectEliminationRank G := by
  classical
  obtain ⟨r, hrinj, helim⟩ := hdel
  let R : V → ℕ := fun x => if hx : x = v then 0 else r ⟨x, hx⟩ + 1
  have hRv : R v = 0 := by simp [R]
  have hRother {x : V} (hx : x ≠ v) : R x = r ⟨x, hx⟩ + 1 := by
    simp [R, hx]
  refine ⟨R, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = v
    · subst x
      by_cases hy : y = v
      · exact hy.symm
      · rw [hRv, hRother hy] at hxy
        omega
    · by_cases hy : y = v
      · subst y
        rw [hRother hx, hRv] at hxy
        omega
      · have hrxy : r ⟨x, hx⟩ = r ⟨y, hy⟩ := by
          rw [hRother hx, hRother hy] at hxy
          omega
        exact congrArg Subtype.val (hrinj hrxy)
  · intro w x y hwx hwy hwrx hwry hxy
    by_cases hw : w = v
    · subst w
      exact hv hwx hwy hxy
    · have hx : x ≠ v := by
        intro hx
        subst x
        rw [hRv] at hwrx
        omega
      have hy : y ≠ v := by
        intro hy
        subst y
        rw [hRv] at hwry
        omega
      have hltx : r ⟨w, hw⟩ < r ⟨x, hx⟩ := by
        rw [hRother hw, hRother hx] at hwrx
        omega
      have hlty : r ⟨w, hw⟩ < r ⟨y, hy⟩ := by
        rw [hRother hw, hRother hy] at hwry
        omega
      exact helim (v := ⟨w, hw⟩) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        hwx hwy hltx hlty (fun h => hxy (congrArg Subtype.val h))

private theorem chordal_elimination_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsChordal G → HasPerfectEliminationRank G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG
    classical
    by_cases hne : Nonempty V
    · let : Nonempty V := hne
      obtain ⟨v, hv⟩ := hG.exists_simplicialVertex
      have hlt : Fintype.card {x : V // x ≠ v} < n := by
        have hlt' := Fintype.card_subtype_lt (p := fun x : V => x ≠ v)
          (x := v) (by simp)
        omega
      have hdel : HasPerfectEliminationRank (G.induce {x | x ≠ v}) :=
        ih (Fintype.card {x : V // x ≠ v}) hlt {x : V // x ≠ v}
          (G.induce {x | x ≠ v}) rfl (hG.induce {x | x ≠ v})
      exact hasPerfectEliminationRank_of_simplicial_delete hv hdel
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro x y _
        exact (hne ⟨x⟩).elim
      · intro v x y _ _ _ _ _
        exact (hne ⟨v⟩).elim

/-- The finite chordal-to-elimination converse. The actual induced-cycle
condition alone supplies all separators, simplicial vertices, and deletion
steps used to construct the rank. -/
theorem IsChordal.hasPerfectEliminationRank {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG : IsChordal G) : HasPerfectEliminationRank G := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact chordal_elimination_aux (Fintype.card V) V G rfl hG

/-- On finite graphs the induced-cycle definition of chordality is equivalent
to the existence of an actual perfect-elimination rank. -/
theorem isChordal_iff_hasPerfectEliminationRank {V : Type u} [Finite V]
    (G : SimpleGraph V) : IsChordal G ↔ HasPerfectEliminationRank G := by
  constructor
  · exact IsChordal.hasPerfectEliminationRank
  · exact HasPerfectEliminationRank.isChordal

end DaisyRips
