/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.AttachmentModels

open Finset Set SimpleGraph

namespace DaisyRips

/-- A line-graph clique is an intersecting family of actual edges, also when
the two chosen members coincide. -/
theorem lineClique_pair_intersects {V : Type*} (G : SimpleGraph V)
    {S : Finset G.edgeSet} (hS : G.lineGraph.IsClique (S : Set G.edgeSet))
    {e f : G.edgeSet} (he : e∈S) (hf : f∈S) :
    ∃ v : V,v∈e.1 ∧ v∈f.1 := by
  by_cases h : e=f
  · subst f
    exact ⟨_,Sym2.out_fst_mem e.1,Sym2.out_fst_mem e.1⟩
  · exact ((SimpleGraph.lineGraph_adj_iff_exists).mp (hS he hf h)).2

/-- An unordered pair meeting all three edges of a triangle is one of those
three edges. This finite intersection fact underlies the star/triangle cover. -/
theorem sym2_meets_triangle_edges {V : Type*} {a b c : V}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (e : Sym2 V)
    (h0 : ∃ v,v∈e ∧ v∈s(a,b)) (h1 : ∃ v,v∈e ∧ v∈s(a,c))
    (h2 : ∃ v,v∈e ∧ v∈s(b,c)) :
    e=s(a,b) ∨ e=s(a,c) ∨ e=s(b,c) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases h0 with ⟨u,hu,hut⟩
    rcases h1 with ⟨v,hv,hvt⟩
    rcases h2 with ⟨w,hw,hwt⟩
    simp only [Sym2.mem_iff] at hu hut hv hvt hw hwt
    simp only [Sym2.eq_iff]
    aesop

/-- Every nonempty line-graph clique is supported on a common vertex or on
one actual root triangle. The triangle alternative supplies all three actual
edges, not a model or a topological assumption. -/
theorem lineClique_star_or_triangle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset G.edgeSet} (hne : S.Nonempty) (hS : G.lineGraph.IsClique (S : Set G.edgeSet)) :
    (∃ v : V,∀ e∈S,v∈e.1) ∨
      ∃ a b c : V,G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        (∀ e∈S,e.1=s(a,b) ∨ e.1=s(a,c) ∨ e.1=s(b,c)) := by
  classical
  obtain ⟨e0,he0⟩ := hne
  obtain ⟨a,b,hab0⟩ : ∃ a b : V,e0.1=s(a,b) := by
    exact Sym2.ind (fun a b => ⟨a,b,rfl⟩) e0.1
  have hab : G.Adj a b := by simpa only [hab0,SimpleGraph.mem_edgeSet] using e0.2
  by_cases hA : ∀ e∈S,a∈e.1
  · exact Or.inl ⟨a,hA⟩
  by_cases hB : ∀ e∈S,b∈e.1
  · exact Or.inl ⟨b,hB⟩
  push Not at hA hB
  obtain ⟨e1,he1,ha1⟩ := hA
  obtain ⟨e2,he2,hb2⟩ := hB
  have hb1 : b∈e1.1 := by
    obtain ⟨v,hv,hv0⟩ := lineClique_pair_intersects G hS he1 he0
    rw [hab0,Sym2.mem_iff] at hv0
    rcases hv0 with rfl|rfl
    · exact False.elim (ha1 hv)
    · exact hv
  have ha2 : a∈e2.1 := by
    obtain ⟨v,hv,hv0⟩ := lineClique_pair_intersects G hS he2 he0
    rw [hab0,Sym2.mem_iff] at hv0
    rcases hv0 with rfl|rfl
    · exact hv
    · exact False.elim (hb2 hv)
  obtain ⟨c,hc1,hc2⟩ := lineClique_pair_intersects G hS he1 he2
  have hac : a≠c := by intro h;exact ha1 (h ▸ hc1)
  have hbc : b≠c := by intro h;exact hb2 (h ▸ hc2)
  have he1eq : e1.1=s(b,c) := (Sym2.mem_and_mem_iff hbc).mp ⟨hb1,hc1⟩
  have he2eq : e2.1=s(a,c) := (Sym2.mem_and_mem_iff hac).mp ⟨ha2,hc2⟩
  have hbcG : G.Adj b c := by simpa only [he1eq,SimpleGraph.mem_edgeSet] using e1.2
  have hacG : G.Adj a c := by simpa only [he2eq,SimpleGraph.mem_edgeSet] using e2.2
  refine Or.inr ⟨a,b,c,hab,hacG,hbcG,?_⟩
  intro e he
  apply sym2_meets_triangle_edges hab.ne hac hbc e.1
  · simpa only [hab0] using lineClique_pair_intersects G hS he he0
  · simpa only [he2eq] using lineClique_pair_intersects G hS he he2
  · simpa only [he1eq] using lineClique_pair_intersects G hS he he1

/-- The actual edge-star vertex set in the line graph. -/
def lineGraphStar {V : Type*} (G : SimpleGraph V) (v : V) : Set G.edgeSet := {e | v∈e.1}

theorem lineGraphStar_isClique {V : Type*} (G : SimpleGraph V) (v : V) :
    G.lineGraph.IsClique (lineGraphStar G v) := by
  intro e he f hf hne
  exact (SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hne,v,he,hf⟩

/-- The actual triangle's three line-graph vertices. -/
def lineGraphTriangle {V : Type*} (G : SimpleGraph V) (a b c : V) : Set G.edgeSet :=
  {e | e.1=s(a,b) ∨ e.1=s(a,c) ∨ e.1=s(b,c)}

theorem lineGraphTriangle_isClique {V : Type*} (G : SimpleGraph V) (a b c : V) :
    G.lineGraph.IsClique (lineGraphTriangle G a b c) := by
  intro e he f hf hne
  apply (SimpleGraph.lineGraph_adj_iff_exists).mpr
  refine ⟨hne,?_⟩
  rcases he with he|he|he <;> rcases hf with hf|hf|hf <;>
    simp only [he,hf,Sym2.mem_iff] <;> aesop

/-- Facewise star/triangle cover: every face of the actual line-graph clique
complex lies in one of these contractible simplices. -/
theorem lineClique_face_star_or_triangle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset G.edgeSet} (hS : S∈cliqueComplex G.lineGraph) :
    (∃ v : V,(S : Set G.edgeSet)⊆lineGraphStar G v) ∨
      ∃ a b c : V,G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        (S : Set G.edgeSet)⊆lineGraphTriangle G a b c :=
  lineClique_star_or_triangle G hS.1 hS.2

end DaisyRips
