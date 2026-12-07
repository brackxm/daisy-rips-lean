/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CliqueSimplexMaps
import DaisyRips.Topology.RootTriangle
import DaisyRips.Topology.EdgeMidpoint

open ContinuousMap Convexity Set

namespace DaisyRips

/-- The three actual edges of a root triangle, in midpoint-column order. -/
def rootTriangleEdge {V : Type*} (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : Fin 3 → G.edgeSet :=
  ![⟨s(a,b),hab⟩,⟨s(a,c),hac⟩,⟨s(b,c),hbc⟩]

theorem rootTriangleEdge_injective {V : Type*} (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Function.Injective (rootTriangleEdge G a b c hab hac hbc) := by
  intro i j h
  have he := congrArg Subtype.val h
  have hAB := G.ne_of_adj hab
  have hAC := G.ne_of_adj hac
  have hBC := G.ne_of_adj hbc
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (simp only [rootTriangleEdge] at he; aesop)


theorem rootTriangleEdge_range {V : Type*} (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Set.range (rootTriangleEdge G a b c hab hac hbc)=lineGraphTriangle G a b c := by
  ext e
  simp only [Set.mem_range,lineGraphTriangle,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [rootTriangleEdge]
  · intro he
    rcases he with he|he|he
    · exact ⟨0,Subtype.ext he.symm⟩
    · exact ⟨1,Subtype.ext he.symm⟩
    · exact ⟨2,Subtype.ext he.symm⟩

noncomputable def lineTriangleSimplexMap {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    C(StdSimplex ℝ (Fin 3),geometricRealization (cliqueComplex G.lineGraph)) :=
  graphCliqueSimplexMap G.lineGraph (rootTriangleEdge G a b c hab hac hbc)
    (by rw [rootTriangleEdge_range];exact lineGraphTriangle_isClique G a b c)

noncomputable def lineTriangleSimplexHomeomorph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    StdSimplex ℝ (Fin 3) ≃ₜ
      {x : geometricRealization (cliqueComplex G.lineGraph) |
        (x.1.weights.support : Set G.edgeSet)⊆lineGraphTriangle G a b c} := by
  classical
  have hc : G.lineGraph.IsClique (Set.range (rootTriangleEdge G a b c hab hac hbc)) := by
    rw [rootTriangleEdge_range];exact lineGraphTriangle_isClique G a b c
  exact (graphCliqueSimplexHomeomorph G.lineGraph (rootTriangleEdge G a b c hab hac hbc)
    (rootTriangleEdge_injective G a b c hab hac hbc) hc).trans
      (Homeomorph.setCongr (by rw [rootTriangleEdge_range]))

noncomputable def lineTriangleReplacement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    C({x : geometricRealization (cliqueComplex G.lineGraph) |
        (x.1.weights.support : Set G.edgeSet)⊆lineGraphTriangle G a b c},
      geometricRealization (cliqueSkeleton G 2)) :=
  (rootTriangleMap G a b c hab hac hbc).comp
    ⟨(lineTriangleSimplexHomeomorph G a b c hab hac hbc).symm,
      (lineTriangleSimplexHomeomorph G a b c hab hac hbc).symm.continuous⟩

theorem rootTriangleMatrix_edgeMidpoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (i : Fin 3) :
    rootTriangleMatrix a b c i=edgeMidpoint (rootTriangleEdge G a b c hab hac hbc i).1 := by
  fin_cases i <;> apply StdSimplex.ext <;>
    simp [rootTriangleMatrix,rootTriangleMidpoint,rootTriangleEdge,
      StdSimplex.weights_convexCombPair,StdSimplex.weights_single,
      StdSimplex.weights_duple,Finsupp.smul_single]

theorem rootTriangleMap_midpoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (x : StdSimplex ℝ (Fin 3)) :
    (rootTriangleMap G a b c hab hac hbc x).1=
      lineEdgeMidpointMap G (lineTriangleSimplexMap G a b c hab hac hbc x).1 := by
  classical
  change simplexBarycentricMap (rootTriangleMatrix a b c) x=
    simplexBarycentricMap (fun e : G.edgeSet => edgeMidpoint e.1)
      (StdSimplex.map (rootTriangleEdge G a b c hab hac hbc) x)
  rw [simplexBarycentricMap_map]
  congr 1
  funext i
  exact rootTriangleMatrix_edgeMidpoint G a b c hab hac hbc i

/-- Every triangle-piece map is the common affine midpoint map. -/
theorem lineTriangleReplacement_midpoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (x : {x : geometricRealization (cliqueComplex G.lineGraph) |
      (x.1.weights.support : Set G.edgeSet)⊆lineGraphTriangle G a b c}) :
    (lineTriangleReplacement G a b c hab hac hbc x).1=lineEdgeMidpointMap G x.1.1 := by
  classical
  let e := lineTriangleSimplexHomeomorph G a b c hab hac hbc
  have he : lineTriangleSimplexMap G a b c hab hac hbc (e.symm x)=x.1 :=
    congrArg Subtype.val (e.apply_symm_apply x)
  change (rootTriangleMap G a b c hab hac hbc (e.symm x)).1=_
  rw [rootTriangleMap_midpoint,he]

end DaisyRips
