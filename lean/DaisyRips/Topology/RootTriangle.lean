/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BarycentricMap
import DaisyRips.Topology.MidpointScalar
import DaisyRips.Topology.ComplexCompact

open ContinuousMap Convexity

namespace DaisyRips

section RootTriangle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual midpoint probability distribution of two vertices. -/
noncomputable def rootTriangleMidpoint (a b : V) : StdSimplex ℝ V :=
  convexCombPair ((1:ℝ)/2) ((1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num)
    (StdSimplex.single a) (StdSimplex.single b)

/-- Source vertices index the three edge midpoints ab, ac, bc. -/
noncomputable def rootTriangleMatrix (a b c : V) : Fin 3 → StdSimplex ℝ V :=
  ![rootTriangleMidpoint a b, rootTriangleMidpoint a c, rootTriangleMidpoint b c]

noncomputable def rootTriangleSimplex (a b c : V) :
    C(StdSimplex ℝ (Fin 3), StdSimplex ℝ V) :=
  simplexBarycentricContinuousMap (rootTriangleMatrix a b c)

/-- Coordinate formula without distinctness assumptions. -/
theorem rootTriangleSimplex_weights (a b c : V) (x : StdSimplex ℝ (Fin 3)) (v : V) :
    (rootTriangleSimplex a b c x).weights v =
      (if a=v then (x.weights 0+x.weights 1)/2 else 0)+
      (if b=v then (x.weights 0+x.weights 2)/2 else 0)+
      (if c=v then (x.weights 1+x.weights 2)/2 else 0) := by
  classical
  simp [rootTriangleSimplex, simplexBarycentricContinuousMap, rootTriangleMatrix,
    rootTriangleMidpoint, simplexBarycentricMap_weights, Fin.sum_univ_three,
    StdSimplex.weights_convexCombPair, StdSimplex.weights_single,
    Finsupp.single_apply, Finsupp.coe_add, Pi.add_apply,
    smul_eq_mul]; split_ifs <;> ring

theorem rootTriangleSimplex_weights_a (a b c : V) (hab : a≠b) (hac : a≠c)
    (x : StdSimplex ℝ (Fin 3)) :
    (rootTriangleSimplex a b c x).weights a=(x.weights 0+x.weights 1)/2 := by
  simp [rootTriangleSimplex_weights, hab.symm, hac.symm]

theorem rootTriangleSimplex_weights_b (a b c : V) (hab : a≠b) (hbc : b≠c)
    (x : StdSimplex ℝ (Fin 3)) :
    (rootTriangleSimplex a b c x).weights b=(x.weights 0+x.weights 2)/2 := by
  simp [rootTriangleSimplex_weights, hab, hbc.symm]

theorem rootTriangleSimplex_weights_c (a b c : V) (hac : a≠c) (hbc : b≠c)
    (x : StdSimplex ℝ (Fin 3)) :
    (rootTriangleSimplex a b c x).weights c=(x.weights 1+x.weights 2)/2 := by
  simp [rootTriangleSimplex_weights, hac, hbc]

theorem rootTriangleSimplex_support (a b c : V) (x : StdSimplex ℝ (Fin 3)) :
    (rootTriangleSimplex a b c x).weights.support ⊆ {a,b,c} := by
  intro v hv
  by_contra h
  have ha : a≠v := fun h' => h (by simp [h'])
  have hb : b≠v := fun h' => h (by simp [h'])
  have hc : c≠v := fun h' => h (by simp [h'])
  have hz : (rootTriangleSimplex a b c x).weights v=0 := by
    simp [rootTriangleSimplex_weights,ha,hb,hc]
  exact (Finsupp.mem_support_iff.mp hv) hz

omit [Fintype V] in
/-- Three pairwise adjacent vertices form an actual root two-skeleton face. -/
theorem rootTriangle_face (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    ({a,b,c} : Finset V) ∈ cliqueSkeleton G 2 := by
  refine ⟨by simp,?_,Finset.card_le_three⟩
  intro v hv w hw hvw
  change v ∈ ({a,b,c} : Finset V) at hv
  change w ∈ ({a,b,c} : Finset V) at hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
  rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl
  all_goals first | exact hAB | exact hAC | exact hBC | exact hAB.symm |
    exact hAC.symm | exact hBC.symm | exact False.elim (hvw rfl)

/-- Actual affine central-triangle map into the root clique two-skeleton. -/
noncomputable def rootTriangleMap (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    C(StdSimplex ℝ (Fin 3), geometricRealization (cliqueSkeleton G 2)) :=
  ⟨fun x => ⟨rootTriangleSimplex a b c x,
      ((cliqueSkeleton G 2).isRelLowerSet_faces (rootTriangle_face G a b c hAB hAC hBC)).2
        (rootTriangleSimplex_support a b c x)
        (rootTriangleSimplex a b c x).support_weights_nonempty⟩,
    (rootTriangleSimplex a b c).continuous.subtype_mk _⟩

/-- The actual closed central triangle: support in abc and no coordinate > 1/2. -/
def rootCentralTriangle (G : SimpleGraph V) (a b c : V) :
    Set (geometricRealization (cliqueSkeleton G 2)) :=
  {y | y.1.weights.support ⊆ {a,b,c} ∧ ∀ v, y.1.weights v ≤ (1:ℝ)/2}

/-- Total mass on a prescribed three-point support. -/
theorem rootTriangle_total_on_support (a b c : V)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (y : StdSimplex ℝ V)
    (hs : y.weights.support ⊆ {a,b,c}) :
    y.weights a+y.weights b+y.weights c=1 := by
  have heq : (∑ v ∈ ({a,b,c} : Finset V), y.weights v)=∑ v, y.weights v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    exact Finsupp.notMem_support_iff.mp (fun h => hv (hs h))
  rw [y.total_of_fintype] at heq
  simpa [hab,hac,hbc,add_assoc] using heq

theorem rootTriangleMap_mem_central (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c)
    (x : StdSimplex ℝ (Fin 3)) :
    rootTriangleMap G a b c hAB hAC hBC x ∈ rootCentralTriangle G a b c := by
  have hab : a≠b := G.ne_of_adj hAB
  have hac : a≠c := G.ne_of_adj hAC
  have hbc : b≠c := G.ne_of_adj hBC
  refine ⟨rootTriangleSimplex_support a b c x,?_⟩
  have ht := x.total_of_fintype
  rw [Fin.sum_univ_three] at ht
  intro v
  change (rootTriangleSimplex a b c x).weights v ≤ (1:ℝ)/2
  by_cases ha : v=a
  · subst v
    rw [rootTriangleSimplex_weights_a a b c hab hac]
    have hn : 0 ≤ x.weights (2 : Fin 3) := x.nonneg 2
    linarith only [ht,hn]
  · by_cases hb : v=b
    · subst v
      rw [rootTriangleSimplex_weights_b a b c hab hbc]
      have hn : 0 ≤ x.weights (1 : Fin 3) := x.nonneg 1
      linarith only [ht,hn]
    · by_cases hc : v=c
      · subst v
        rw [rootTriangleSimplex_weights_c a b c hac hbc]
        have hn : 0 ≤ x.weights (0 : Fin 3) := x.nonneg 0
        linarith only [ht,hn]
      · simp [rootTriangleSimplex_weights,Ne.symm ha,Ne.symm hb,Ne.symm hc]

theorem rootTriangle_injective (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    Function.Injective (rootTriangleMap G a b c hAB hAC hBC) := by
  intro x y h
  have ha := congrArg (fun z : geometricRealization (cliqueSkeleton G 2) => z.1.weights a) h
  have hb := congrArg (fun z : geometricRealization (cliqueSkeleton G 2) => z.1.weights b) h
  have hc := congrArg (fun z : geometricRealization (cliqueSkeleton G 2) => z.1.weights c) h
  change (rootTriangleSimplex a b c x).weights a=(rootTriangleSimplex a b c y).weights a at ha
  change (rootTriangleSimplex a b c x).weights b=(rootTriangleSimplex a b c y).weights b at hb
  change (rootTriangleSimplex a b c x).weights c=(rootTriangleSimplex a b c y).weights c at hc
  rw [rootTriangleSimplex_weights_a a b c (G.ne_of_adj hAB) (G.ne_of_adj hAC),
    rootTriangleSimplex_weights_a a b c (G.ne_of_adj hAB) (G.ne_of_adj hAC)] at ha
  rw [rootTriangleSimplex_weights_b a b c (G.ne_of_adj hAB) (G.ne_of_adj hBC),
    rootTriangleSimplex_weights_b a b c (G.ne_of_adj hAB) (G.ne_of_adj hBC)] at hb
  rw [rootTriangleSimplex_weights_c a b c (G.ne_of_adj hAC) (G.ne_of_adj hBC),
    rootTriangleSimplex_weights_c a b c (G.ne_of_adj hAC) (G.ne_of_adj hBC)] at hc
  apply StdSimplex.ext
  ext i
  fin_cases i
  · change x.weights 0=y.weights 0
    linarith only [ha,hb,hc]
  · change x.weights 1=y.weights 1
    linarith only [ha,hb,hc]
  · change x.weights 2=y.weights 2
    linarith only [ha,hb,hc]

/-- Explicit source probability weights for a point in the central triangle. -/
noncomputable def rootTriangleSource (a b c : V) (y : StdSimplex ℝ V)
    (hs : y.weights.support ⊆ {a,b,c})
    (hh : ∀ v, y.weights v ≤ (1:ℝ)/2)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) : StdSimplex ℝ (Fin 3) := by
  let w : Fin 3 → ℝ := ![1-2*y.weights c,1-2*y.weights b,1-2*y.weights a]
  refine ⟨Finsupp.equivFunOnFinite.symm w,?_,?_⟩
  · intro i
    fin_cases i <;> dsimp [w] <;> linarith [hh a,hh b,hh c]
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i,w i)=1
    rw [Fin.sum_univ_three]
    dsimp [w]
    have ht := rootTriangle_total_on_support a b c hab hac hbc y hs
    linarith

@[simp] theorem rootTriangleSource_zero (a b c : V) (y : StdSimplex ℝ V) hs hh hab hac hbc :
    (rootTriangleSource a b c y hs hh hab hac hbc).weights 0=1-2*y.weights c := rfl
@[simp] theorem rootTriangleSource_one (a b c : V) (y : StdSimplex ℝ V) hs hh hab hac hbc :
    (rootTriangleSource a b c y hs hh hab hac hbc).weights 1=1-2*y.weights b := rfl
@[simp] theorem rootTriangleSource_two (a b c : V) (y : StdSimplex ℝ V) hs hh hab hac hbc :
    (rootTriangleSource a b c y hs hh hab hac hbc).weights 2=1-2*y.weights a := rfl

/-- The explicit inverse weights are precisely the proved central
midpoint max/min formulas, not a separate choice of preimage. -/
theorem rootTriangleSource_midpoint (a b c : V) (y : StdSimplex ℝ V)
    (hs : y.weights.support ⊆ {a,b,c}) (hh : ∀ v, y.weights v ≤ (1:ℝ)/2)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (rootTriangleSource a b c y hs hh hab hac hbc).weights 0=midpointEdge (y.weights a) (y.weights b) ∧
    (rootTriangleSource a b c y hs hh hab hac hbc).weights 1=midpointEdge (y.weights a) (y.weights c) ∧
    (rootTriangleSource a b c y hs hh hab hac hbc).weights 2=midpointEdge (y.weights b) (y.weights c) := by
  have ht := rootTriangle_total_on_support a b c hab hac hbc y hs
  obtain ⟨_,_,_,h₀,h₁,h₂⟩ := midpoint_central
    (y.weights a) (y.weights b) (y.weights c) ht (hh a) (hh b) (hh c)
  exact ⟨(rootTriangleSource_zero a b c y hs hh hab hac hbc).trans h₀.symm,
    (rootTriangleSource_one a b c y hs hh hab hac hbc).trans h₁.symm,
    (rootTriangleSource_two a b c y hs hh hab hac hbc).trans h₂.symm⟩

theorem rootTriangleSimplex_source (a b c : V) (y : StdSimplex ℝ V) hs hh hab hac hbc :
    rootTriangleSimplex a b c (rootTriangleSource a b c y hs hh hab hac hbc)=y := by
  have ht := rootTriangle_total_on_support a b c hab hac hbc y hs
  apply StdSimplex.ext
  ext v
  by_cases ha : v=a
  · subst v
    rw [rootTriangleSimplex_weights_a a b c hab hac]
    simp only [rootTriangleSource_zero,rootTriangleSource_one]
    linarith
  · by_cases hb : v=b
    · subst v
      rw [rootTriangleSimplex_weights_b a b c hab hbc]
      simp only [rootTriangleSource_zero,rootTriangleSource_two]
      linarith
    · by_cases hc : v=c
      · subst v
        rw [rootTriangleSimplex_weights_c a b c hac hbc]
        simp only [rootTriangleSource_one,rootTriangleSource_two]
        linarith
      · have hv : v ∉ ({a,b,c} : Finset V) := by simp [ha,hb,hc]
        have hy : y.weights v=0 := Finsupp.notMem_support_iff.mp (fun h => hv (hs h))
        simp [rootTriangleSimplex_weights,Ne.symm ha,Ne.symm hb,Ne.symm hc,hy]

/-- Exact image of the actual midpoint triangle map. -/
theorem rootTriangle_range (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    Set.range (rootTriangleMap G a b c hAB hAC hBC)=rootCentralTriangle G a b c := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact rootTriangleMap_mem_central G a b c hAB hAC hBC x
  · intro hy
    refine ⟨rootTriangleSource a b c y.1 hy.1 hy.2
      (G.ne_of_adj hAB) (G.ne_of_adj hAC) (G.ne_of_adj hBC),?_⟩
    apply Subtype.ext
    exact rootTriangleSimplex_source a b c y.1 hy.1 hy.2 _ _ _

theorem isClosed_rootCentralTriangle (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    IsClosed (rootCentralTriangle G a b c) := by
  rw [← rootTriangle_range G a b c hAB hAC hBC]
  exact (isCompact_range (rootTriangleMap G a b c hAB hAC hBC).continuous).isClosed

/-- Actual central-triangle map with its exact image as codomain. -/
noncomputable def rootTriangleCentralMap (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    C(StdSimplex ℝ (Fin 3), {y // y ∈ rootCentralTriangle G a b c}) :=
  ⟨fun x => ⟨rootTriangleMap G a b c hAB hAC hBC x,
    rootTriangleMap_mem_central G a b c hAB hAC hBC x⟩,
    (rootTriangleMap G a b c hAB hAC hBC).continuous.subtype_mk _⟩

theorem rootTriangleCentralMap_bijective (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    Function.Bijective (rootTriangleCentralMap G a b c hAB hAC hBC) := by
  constructor
  · intro x y h
    apply rootTriangle_injective G a b c hAB hAC hBC
    exact congrArg Subtype.val h
  · intro y
    have hy : y.1 ∈ Set.range (rootTriangleMap G a b c hAB hAC hBC) := by
      rw [rootTriangle_range G a b c hAB hAC hBC]
      exact y.2
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩

/-- Homeomorphism onto the actual closed central triangle, through the
continuous bijection from the compact standard two-simplex. -/
noncomputable def rootTriangleHomeomorph (G : SimpleGraph V) (a b c : V)
    (hAB : G.Adj a b) (hAC : G.Adj a c) (hBC : G.Adj b c) :
    StdSimplex ℝ (Fin 3) ≃ₜ {y // y ∈ rootCentralTriangle G a b c} :=
  (Equiv.ofBijective (rootTriangleCentralMap G a b c hAB hAC hBC)
    (rootTriangleCentralMap_bijective G a b c hAB hAC hBC)).toHomeomorphOfContinuousClosed
      (rootTriangleCentralMap G a b c hAB hAC hBC).continuous
      (rootTriangleCentralMap G a b c hAB hAC hBC).continuous.isClosedMap

end RootTriangle
end DaisyRips
