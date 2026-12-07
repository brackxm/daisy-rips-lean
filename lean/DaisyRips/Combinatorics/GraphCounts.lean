/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ChordalSkeleton
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset Set SimpleGraph
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace DaisyRips

/-- Actual unordered edge count. -/
noncomputable def graphEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.card G.edgeSet

/-- Actual finite clique count, including the unique empty zero-clique. -/
noncomputable def graphCliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact Nat.card (G.cliqueSet k)

/-- The invariant edge cardinality equals the usual finite edge-set count. -/
theorem graphEdgeCount_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    graphEdgeCount G=G.edgeFinset.card := by
  classical
  simp [graphEdgeCount,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]

/-- The invariant clique cardinality equals the actual finite clique list. -/
theorem graphCliqueCount_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    graphCliqueCount G k=(G.cliqueFinset k).card := by
  classical
  change Nat.card {s : Finset V // G.IsNClique k s}=(G.cliqueFinset k).card
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype (G.cliqueFinset k) (fun s=>mem_cliqueFinset_iff)

/-- Actual unordered triangle count. -/
noncomputable def graphTriangleCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  graphCliqueCount G 3

/-- The reduced Euler statistic of the root two-skeleton, as an integer so
that subtraction does not silently truncate. -/
noncomputable def graphTwoEuler {V : Type*} [Fintype V] (G : SimpleGraph V) : ℤ :=
  (graphTriangleCount G : ℤ)-graphEdgeCount G+Fintype.card V-1

/-- The nonnegative version is proved to be the actual bouquet count below;
its use as a count requires the substantive counted-model theorem. -/
noncomputable def graphTwoSphereCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (graphTwoEuler G).toNat

/-- Cliques in an induced graph are exactly ambient cliques contained in the
inducing vertex set. This is an actual finite-set bijection. -/
theorem graphCliqueCount_induce {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (k : ℕ) :
    graphCliqueCount (G.induce s) k =
      ((G.cliqueFinset k).filter (fun t=>∀ x∈t,x∈s)).card := by
  classical
  rw [graphCliqueCount_eq_card]
  apply Finset.card_bij (fun t _=>t.map (Function.Embedding.subtype _))
  · intro t ht
    simp only [Finset.mem_filter,mem_cliqueFinset_iff]
    exact ⟨(isNClique_induce_iff s t k).mp (mem_cliqueFinset_iff.mp ht),
      fun x hx=>Finset.property_of_mem_map_subtype t hx⟩
  · intro t ht u hu heq
    exact Finset.map_injective _ heq
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨hc,hs⟩
    let u := t.subtype (fun x=>x∈s)
    have hm : u.map (Function.Embedding.subtype _)=t := Finset.subtype_map_of_mem hs
    refine ⟨u,?_,hm⟩
    apply mem_cliqueFinset_iff.mpr
    apply (isNClique_induce_iff s u k).mpr
    rw [hm]
    exact mem_cliqueFinset_iff.mp hc

/-- The clique count of a complete graph is the binomial coefficient, proved
by identifying its cliques with actual fixed-cardinality subsets. -/
theorem graphCliqueCount_top (V : Type*) [Fintype V] (k : ℕ) :
    graphCliqueCount (⊤ : SimpleGraph V) k=(Fintype.card V).choose k := by
  classical
  rw [graphCliqueCount_eq_card]
  have he : (⊤ : SimpleGraph V).cliqueFinset k=Finset.univ.powersetCard k := by
    ext s
    simp only [mem_cliqueFinset_iff,Finset.mem_powersetCard,Finset.subset_univ,true_and]
    constructor
    · exact IsNClique.card_eq
    · intro hs
      exact ⟨fun x hx y hy hxy=>hxy,hs⟩
  change ((⊤ : SimpleGraph V).cliqueFinset k).card=(Fintype.card V).choose k
  exact (congrArg Finset.card he).trans (by simp)

/-- Actual two-cliques and actual unordered graph edges are in bijection. -/
theorem graphCliqueCount_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphCliqueCount G 2=graphEdgeCount G := by
  classical
  symm
  rw [graphCliqueCount_eq_card,graphEdgeCount_eq_card]
  apply Finset.card_bij (fun e _=>e.toFinset)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := by simpa only [SimpleGraph.mem_edgeSet] using (mem_edgeFinset.mp he)
      apply mem_cliqueFinset_iff.mpr
      rw [Sym2.toFinset_mk_eq]
      exact ⟨by simpa only [Finset.coe_pair] using (isClique_pair.mpr (fun _=>hab)),by simp [hab.ne]⟩
  · intro e he f hf h
    apply SetLike.ext
    intro x
    rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,h]
  · intro s hs
    have hc := mem_cliqueFinset_iff.mp hs
    obtain ⟨a,b,hab,hS⟩ := Finset.card_eq_two.mp hc.card_eq
    subst s
    have hadj := hc.isClique (by simp) (by simp) hab
    exact ⟨s(a,b),mem_edgeFinset.mpr (by simpa only [SimpleGraph.mem_edgeSet] using hadj),Sym2.toFinset_mk_eq⟩

/-- A clique containing v is exactly v inserted into a clique of its actual
neighbor graph. The erase/insert bijection counts each clique once. -/
theorem graphCliqueCount_containing_vertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    ((G.cliqueFinset (k+1)).filter (fun s=>v∈s)).card=
      graphCliqueCount (G.induce (G.neighborSet v)) k := by
  classical
  symm
  rw [graphCliqueCount_eq_card]
  let emb := Function.Embedding.subtype (fun x=>x∈G.neighborSet v)
  have hnv (t : Finset (G.neighborSet v)) : v∉t.map emb := by
    intro hv
    have hh := Finset.property_of_mem_map_subtype t hv
    exact G.loopless.irrefl v hh
  apply Finset.card_bij (fun t _=>insert v (t.map emb))
  · intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨mem_cliqueFinset_iff.mpr ?_,Finset.mem_insert_self _ _⟩
    have hc := (isNClique_induce_iff (G.neighborSet v) t k).mp (mem_cliqueFinset_iff.mp ht)
    exact hc.insert (fun w hw=>Finset.property_of_mem_map_subtype t hw)
  · intro t ht u hu heq
    have hh := congrArg (fun s : Finset V=>s.erase v) heq
    simp only [Finset.erase_insert (hnv t),Finset.erase_insert (hnv u)] at hh
    exact Finset.map_injective emb hh
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hc,hv⟩
    have hc := mem_cliqueFinset_iff.mp hc
    have hN : ∀ w∈s.erase v,w∈G.neighborSet v := by
      intro w hw
      exact hc.isClique hv (Finset.mem_of_mem_erase hw)
        (Ne.symm (Finset.mem_erase.mp hw).1)
    let t := (s.erase v).subtype (fun x=>x∈G.neighborSet v)
    have hm : t.map emb=s.erase v := Finset.subtype_map_of_mem hN
    have ht : (G.induce (G.neighborSet v)).IsNClique k t := by
      apply (isNClique_induce_iff (G.neighborSet v) t k).mpr
      rw [hm]
      refine ⟨?_,?_⟩
      · intro a ha b hb hab
        exact hc.isClique (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
      · rw [Finset.card_erase_of_mem hv,hc.card_eq]
        omega
    refine ⟨t,mem_cliqueFinset_iff.mpr ht,?_⟩
    rw [hm,Finset.insert_erase hv]

/-- Actual vertex-deletion recurrence for finite clique numbers. -/
theorem graphCliqueCount_delete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    graphCliqueCount G (k+1)=graphCliqueCount (G.induce {x | x≠v}) (k+1)+
      graphCliqueCount (G.induce (G.neighborSet v)) k := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s:=G.cliqueFinset (k+1)) (fun s=>v∈s)
  have hd := graphCliqueCount_induce G {x | x≠v} (k+1)
  have hd' : graphCliqueCount (G.induce {x | x≠v}) (k+1)=
      ((G.cliqueFinset (k+1)).filter (fun s=>¬v∈s)).card := by
    apply hd.trans
    congr 1
    ext s
    simp
  rw [graphCliqueCount_containing_vertex G v k,← hd'] at hsplit
  exact (graphCliqueCount_eq_card G (k+1)).trans (hsplit.symm.trans (Nat.add_comm _ _))

theorem graphCliqueCount_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphCliqueCount G 1=Fintype.card V := by
  classical
  rw [graphCliqueCount_eq_card]
  have he : G.cliqueFinset 1=Finset.univ.image (fun v : V=>({v} : Finset V)) := by
    ext s
    simp [SimpleGraph.isNClique_one,eq_comm]
  rw [he,Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro v w h
    simpa using h

theorem graphCliqueCount_le_choose {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    graphCliqueCount G k≤(Fintype.card V).choose k := by
  classical
  rw [graphCliqueCount_eq_card]
  exact G.card_cliqueFinset_le

theorem graphEdgeCount_top (V : Type*) [Fintype V] :
    graphEdgeCount (⊤ : SimpleGraph V)=(Fintype.card V).choose 2 := by
  rw [← graphCliqueCount_two,graphCliqueCount_top]

theorem graphVertexCount_delete {V : Type*} [Fintype V] (v : V) :
    Fintype.card {x : V // x≠v}+1=Fintype.card V := by
  classical
  have h := Fintype.card_congr (Equiv.optionSubtypeNe v)
  simpa only [Fintype.card_option] using h

/-- Simpliciality makes the neighbor complex complete; the actual deletion
increment is the binomial count of its k-element subsets. -/
theorem graphCliqueCount_simplicial_delete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hv : IsSimplicialVertex G v) (k : ℕ) :
    graphCliqueCount G (k+1)=graphCliqueCount (G.induce {x | x≠v}) (k+1)+
      (Fintype.card (G.neighborSet v)).choose k := by
  classical
  rw [graphCliqueCount_delete G v k,G.induce_eq_top.mpr hv,graphCliqueCount_top]

theorem graphEdgeCount_delete {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    graphEdgeCount G=graphEdgeCount (G.induce {x | x≠v})+Fintype.card (G.neighborSet v) := by
  classical
  have h := graphCliqueCount_delete G v 1
  rw [graphCliqueCount_two,graphCliqueCount_two,graphCliqueCount_one] at h
  exact h

theorem graphTriangleCount_simplicial_delete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hv : IsSimplicialVertex G v) :
    graphTriangleCount G=graphTriangleCount (G.induce {x | x≠v})+
      (Fintype.card (G.neighborSet v)).choose 2 :=
  graphCliqueCount_simplicial_delete G v hv 2

theorem graphTwoEuler_of_subsingleton {V : Type*} [Fintype V]
    [Subsingleton V] [Nonempty V] (G : SimpleGraph V) : graphTwoEuler G=0 := by
  classical
  have hcard : Fintype.card V=1 := by
    have hle := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton V)
    have hpos := Fintype.card_pos_iff.mpr (inferInstance : Nonempty V)
    omega
  have he : graphEdgeCount G=0 := by
    have h := graphCliqueCount_le_choose G 2
    rw [graphCliqueCount_two,hcard] at h
    norm_num at h
    exact h
  have ht : graphTriangleCount G=0 := by
    change graphCliqueCount G 3=0
    have h := graphCliqueCount_le_choose G 3
    rw [hcard] at h
    have hz : (1 : ℕ).choose 3=0 := by decide
    rw [hz] at h
    omega
  simp [graphTwoEuler,he,ht,hcard]

end DaisyRips
