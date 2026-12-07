/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.EdgeMidpoint

open Finset Set Convexity ContinuousMap
open scoped Classical

namespace DaisyRips

/-- The actual graph obtained by subdividing every edge once. Original
vertices and edge midpoints are distinct tagged vertices. -/
def edgeSubdivisionGraph {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y := match x,y with
    | .inl v,.inr e => v∈e.1
    | .inr e,.inl v => v∈e.1
    | _,_ => False
  symm.symm x y h := by cases x <;> cases y <;> exact h
  loopless.irrefl x := by cases x <;> simp

@[simp] theorem edgeSubdivisionGraph_adj_left_right {V : Type*} (G : SimpleGraph V)
    (v : V) (e : G.edgeSet) :
    (edgeSubdivisionGraph G).Adj (.inl v) (.inr e) ↔ v∈e.1 := Iff.rfl

@[simp] theorem edgeSubdivisionGraph_not_adj_left {V : Type*} (G : SimpleGraph V)
    (v w : V) : ¬(edgeSubdivisionGraph G).Adj (.inl v) (.inl w) := by
  exact not_false

@[simp] theorem edgeSubdivisionGraph_not_adj_right {V : Type*} (G : SimpleGraph V)
    (e f : G.edgeSet) : ¬(edgeSubdivisionGraph G).Adj (.inr e) (.inr f) := by
  exact not_false

/-- A nonempty subdivided face is an original singleton or lies in one
actual incidence edge. The midpoint singleton is included in the second
alternative, by choosing either endpoint of its original edge. -/
theorem edgeSubdivision_face_cases {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset (V ⊕ G.edgeSet)} (hS : S∈cliqueComplex (edgeSubdivisionGraph G)) :
    (∃ v : V,S={Sum.inl v}) ∨
      ∃ (v : V) (e : G.edgeSet),v∈e.1 ∧ S⊆{Sum.inl v,Sum.inr e} := by
  classical
  by_cases hr : ∃ e : G.edgeSet,Sum.inr e∈S
  · obtain ⟨e,he⟩ := hr
    by_cases hl : ∃ v : V,Sum.inl v∈S
    · obtain ⟨v,hv⟩ := hl
      refine Or.inr ⟨v,e,hS.2 hv he (by simp),?_⟩
      intro x hx
      cases x with
      | inl w =>
        have hw : w=v := by
          by_contra h
          exact hS.2 hx hv (by simpa using h)
        simp [hw]
      | inr f =>
        have hf : f=e := by
          by_contra h
          exact hS.2 hx he (by simpa using h)
        simp [hf]
    · refine Or.inr ⟨e.1.out.1,e,Sym2.out_fst_mem e.1,?_⟩
      intro x hx
      cases x with
      | inl w => exact False.elim (hl ⟨w,hx⟩)
      | inr f =>
        have hf : f=e := by
          by_contra h
          exact hS.2 hx he (by simpa using h)
        simp [hf]
  · obtain ⟨x,hx⟩ := hS.1
    cases x with
    | inr e => exact False.elim (hr ⟨e,hx⟩)
    | inl v =>
      refine Or.inl ⟨v,Finset.Subset.antisymm ?_ (by simpa using hx)⟩
      intro y hy
      cases y with
      | inr e => exact False.elim (hr ⟨e,hy⟩)
      | inl w =>
        have hw : w=v := by
          by_contra h
          exact hS.2 hy hx (by simpa using h)
        simp [hw]

/-- The vertex distribution defining the geometric subdivision map. -/
noncomputable def edgeSubdivisionMatrix {V : Type*} (G : SimpleGraph V) :
    V ⊕ G.edgeSet → StdSimplex ℝ V
  | .inl v => StdSimplex.single v
  | .inr e => edgeMidpoint e.1

theorem edgeMidpoint_support {V : Type*} [DecidableEq V] (e : Sym2 V) :
    (edgeMidpoint e).weights.support ⊆ e.toFinset := by
  induction e using Sym2.ind with
  | _ a b =>
    intro v hv
    have h : v=a ∨ v=b := by
      by_contra hh
      push Not at hh
      exact (Finsupp.mem_support_iff.mp hv) (by
        simp [edgeMidpoint_mk,StdSimplex.weights_duple,
          Ne.symm hh.1,Ne.symm hh.2])
    simpa using h

/-- Affine on each actual subdivided edge, with image the corresponding
half of an original edge in the graph's ONE-dimensional complex. -/
noncomputable def edgeSubdivisionRealizationMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    C(geometricRealization (cliqueComplex (edgeSubdivisionGraph G)),
      geometricRealization (cliqueSkeleton G 1)) := by
  classical
  refine realizationBarycentricMap _ _ (edgeSubdivisionMatrix G) ?_
  intro S hS
  rcases edgeSubdivision_face_cases G hS with ⟨v,rfl⟩|⟨v,e,hve,hS⟩
  · refine ⟨{v},(cliqueSkeleton G 1).singleton_mem v,?_⟩
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst i
    simp [edgeSubdivisionMatrix,StdSimplex.weights_single]
  · refine ⟨e.1.toFinset,?_,?_⟩
    · obtain ⟨a,b,he⟩ : ∃ a b : V,e.1=s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) e.1
      have hab : G.Adj a b := by simpa only [he,SimpleGraph.mem_edgeSet] using e.2
      rw [he]
      have hpair : s(a,b).toFinset=({a,b}:Finset V) := by
        ext w
        simp only [Sym2.mem_toFinset,Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton]
      rw [hpair]
      refine ⟨by simp,?_,Finset.card_le_two⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe,Finset.mem_insert,
        Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact False.elim (hxy rfl)
      · exact hab
      · exact hab.symm
      · exact False.elim (hxy rfl)
    · intro i hi
      have hi' := hS hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
      rcases hi' with rfl|rfl
      · intro w hw
        have hwv : w=v := by simpa [edgeSubdivisionMatrix,StdSimplex.weights_single] using hw
        subst w
        simpa using hve
      · exact edgeMidpoint_support e.1

/-- Coordinates on a simplex supported on two distinct vertices. -/
theorem simplex_pair_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (x : StdSimplex ℝ I) (a b : I) (hs : x.weights.support⊆{a,b}) (i : I) :
    x.weights i=if i=a then x.weights a else if i=b then x.weights b else 0 := by
  split_ifs with ha hb
  · exact congrArg x.weights ha
  · exact congrArg x.weights hb
  · exact Finsupp.notMem_support_iff.mp (fun hi => by
      have h := hs hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      exact h.elim ha hb)

/-- Total mass on a pair, allowing either endpoint weight to vanish. -/
theorem simplex_pair_total {I : Type*} [Fintype I] [DecidableEq I]
    (x : StdSimplex ℝ I) (a b : I) (hab : a≠b) (hs : x.weights.support⊆{a,b}) :
    x.weights a+x.weights b=1 := by
  have ht : (∑ i∈({a,b}:Finset I),x.weights i)=∑ i,x.weights i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact Finsupp.notMem_support_iff.mp (fun h => hi (hs h))
  rw [x.total_of_fintype] at ht
  simpa [hab] using ht

/-- A barycentric matrix on a two-vertex support is the corresponding
convex linear combination of its two columns. -/
theorem simplexBarycentricMap_pair_weights {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (m : I→StdSimplex ℝ J) (x : StdSimplex ℝ I)
    (a b : I) (hab : a≠b) (hs : x.weights.support⊆{a,b}) (j : J) :
    (simplexBarycentricMap m x).weights j=
      x.weights a*(m a).weights j+x.weights b*(m b).weights j := by
  rw [simplexBarycentricMap_weights]
  have ht : (∑ i∈({a,b}:Finset I),x.weights i*(m i).weights j)=
      ∑ i,x.weights i*(m i).weights j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp (fun h => hi (hs h)),zero_mul]
  rw [←ht]
  simp [hab]

/-- The scalar carried by an unordered midpoint vertex. -/
noncomputable def subdivisionEdgeCoordinate {V : Type*} (x : StdSimplex ℝ V) :
    Sym2 V→ℝ :=
  Sym2.lift ⟨fun a b => 2*min (x.weights a) (x.weights b),by
    intro a b
    change 2*min (x.weights a) (x.weights b)=2*min (x.weights b) (x.weights a)
    rw [min_comm]⟩

@[simp] theorem subdivisionEdgeCoordinate_mk {V : Type*} (x : StdSimplex ℝ V)
    (a b : V) : subdivisionEdgeCoordinate x s(a,b)=2*min (x.weights a) (x.weights b) := rfl

/-- On an incidence edge the midpoint map has an explicit, injective
half-edge parametrization. -/
theorem edgeSubdivision_pair_image {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : StdSimplex ℝ (V⊕G.edgeSet)) (v w : V)
    (e : G.edgeSet) (he : e.1=s(v,w))
    (hs : x.weights.support⊆{Sum.inl v,Sum.inr e}) (u : V) :
    (simplexBarycentricMap (edgeSubdivisionMatrix G) x).weights u=
      (if u=v then x.weights (.inl v)+x.weights (.inr e)/2 else
        if u=w then x.weights (.inr e)/2 else 0) := by
  have hvw : v≠w := (show G.Adj v w by
    simpa only [he,SimpleGraph.mem_edgeSet] using e.2).ne
  rw [simplexBarycentricMap_pair_weights _ _ (.inl v) (.inr e) (by simp) hs]
  by_cases hu : u=v
  · subst u
    simp [edgeSubdivisionMatrix,he,edgeMidpoint_mk,StdSimplex.weights_single,
      StdSimplex.weights_duple,Ne.symm hvw]; ring
  · by_cases huw : u=w
    · subst u
      simp [edgeSubdivisionMatrix,he,edgeMidpoint_mk,StdSimplex.weights_single,
        StdSimplex.weights_duple,Ne.symm hvw]; ring
    · simp [edgeSubdivisionMatrix,he,edgeMidpoint_mk,StdSimplex.weights_single,
        StdSimplex.weights_duple,hu,huw]

/-- Exact recovery on either closed half-edge, including the common
midpoint and original endpoint. -/
theorem edgeSubdivision_pair_recovery {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : StdSimplex ℝ (V⊕G.edgeSet)) (v w : V)
    (e : G.edgeSet) (he : e.1=s(v,w))
    (hs : x.weights.support⊆{Sum.inl v,Sum.inr e}) :
    (∀ u : V,x.weights (.inl u)=
      max 0 (2*(simplexBarycentricMap (edgeSubdivisionMatrix G) x).weights u-1)) ∧
    (∀ f : G.edgeSet,x.weights (.inr f)=
      subdivisionEdgeCoordinate (simplexBarycentricMap (edgeSubdivisionMatrix G) x) f.1) := by
  classical
  have hvw : v≠w := (show G.Adj v w by
    simpa only [he,SimpleGraph.mem_edgeSet] using e.2).ne
  have ht := simplex_pair_total x (.inl v) (.inr e) (by simp) hs
  have ha : (0:ℝ)≤x.weights (.inl v) := x.nonneg (.inl v)
  have hb : (0:ℝ)≤x.weights (.inr e) := x.nonneg (.inr e)
  constructor
  · intro u
    rw [simplex_pair_coordinates x (.inl v) (.inr e) hs (.inl u),
      edgeSubdivision_pair_image G x v w e he hs]
    by_cases hu : u=v
    · subst u
      simp only [ite_true]
      rw [max_eq_right (by linarith)]
      linarith
    · by_cases huw : u=w
      · subst u
        simp only [Sum.inl.injEq,hu,ite_false,ite_true,reduceCtorEq]
        exact (max_eq_left (by linarith)).symm
      · simp [hu,huw]
  · intro f
    by_cases hf : f=e
    · subst f
      rw [he,subdivisionEdgeCoordinate_mk]
      rw [edgeSubdivision_pair_image G x v w e he hs,
        edgeSubdivision_pair_image G x v w e he hs]
      simp only [ite_true,ite_false,Ne.symm hvw]
      rw [min_eq_right (by linarith)]
      ring
    · have hx : x.weights (.inr f)=0 := by
        rw [simplex_pair_coordinates x (.inl v) (.inr e) hs (.inr f)]
        simp [hf]
      rw [hx]
      obtain ⟨a,b,hf'⟩ : ∃ a b : V,f.1=s(a,b) := Sym2.ind (fun a b=>⟨a,b,rfl⟩) f.1
      have hab : a≠b := (show G.Adj a b by
        simpa only [hf',SimpleGraph.mem_edgeSet] using f.2).ne
      rw [hf',subdivisionEdgeCoordinate_mk]
      have hbad : ¬((a=v ∧ b=w) ∨ (a=w ∧ b=v)) := by
        intro h
        apply hf
        apply Subtype.ext
        rw [hf',he]
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have hout : (a≠v ∧ a≠w) ∨ (b≠v ∧ b≠w) := by
        by_cases hav : a=v
        · refine Or.inr ⟨?_,?_⟩
          · intro hbv;exact hab (hav.trans hbv.symm)
          · intro hbw;exact hbad (Or.inl ⟨hav,hbw⟩)
        · by_cases haw : a=w
          · refine Or.inr ⟨?_,?_⟩
            · intro hbv;exact hbad (Or.inr ⟨haw,hbv⟩)
            · intro hbw;exact hab (haw.trans hbw.symm)
          · exact Or.inl ⟨hav,haw⟩
      rcases hout with ⟨hav,haw⟩|⟨hbv,hbw⟩
      · have hza : (simplexBarycentricMap (edgeSubdivisionMatrix G) x).weights a=0 := by
          rw [edgeSubdivision_pair_image G x v w e he hs]
          simp [hav,haw]
        rw [hza,min_eq_left (show (0:ℝ)≤
          (simplexBarycentricMap (edgeSubdivisionMatrix G) x).weights b from
            (simplexBarycentricMap (edgeSubdivisionMatrix G) x).nonneg b)]
        ring
      · have hzb : (simplexBarycentricMap (edgeSubdivisionMatrix G) x).weights b=0 := by
          rw [edgeSubdivision_pair_image G x v w e he hs]
          simp [hbv,hbw]
        rw [hzb,min_eq_right (show (0:ℝ)≤
          (simplexBarycentricMap (edgeSubdivisionMatrix G) x).weights a from
            (simplexBarycentricMap (edgeSubdivisionMatrix G) x).nonneg a)]
        ring

/-- A singleton-supported probability distribution is its indicated vertex. -/
theorem simplex_eq_single_of_support_eq_singleton {I : Type*} [DecidableEq I]
    (x : StdSimplex ℝ I) (a : I) (hs : x.weights.support={a}) :
    x=StdSimplex.single a := by
  have ht : (∑ i∈x.weights.support,x.weights i)=1 := x.total
  rw [hs] at ht
  have ha : x.weights a=1 := by simpa using ht
  apply StdSimplex.ext
  ext i
  by_cases hi : i=a
  · subst i
    simpa [StdSimplex.weights_single,Finsupp.single_apply] using ha
  · have hz : x.weights i=0 := Finsupp.notMem_support_iff.mp (by simp [hs,hi])
    simp [StdSimplex.weights_single,Ne.symm hi,hz]

/-- The global inverse coordinate formula on every actual subdivided face. -/
theorem edgeSubdivision_recovery {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (x : geometricRealization (cliqueComplex (edgeSubdivisionGraph G))) :
    (∀ u : V,x.1.weights (.inl u)=
      max 0 (2*(edgeSubdivisionRealizationMap G x).1.weights u-1)) ∧
    (∀ f : G.edgeSet,x.1.weights (.inr f)=
      subdivisionEdgeCoordinate (edgeSubdivisionRealizationMap G x).1 f.1) := by
  classical
  rcases edgeSubdivision_face_cases G x.2 with ⟨v,hv⟩|⟨v,e,hve,hs⟩
  · have hx := simplex_eq_single_of_support_eq_singleton x.1 (.inl v) hv
    change (∀ u,x.1.weights (.inl u)=
      max 0 (2*(simplexBarycentricMap (edgeSubdivisionMatrix G) x.1).weights u-1)) ∧
      (∀ f,x.1.weights (.inr f)=
        subdivisionEdgeCoordinate (simplexBarycentricMap (edgeSubdivisionMatrix G) x.1) f.1)
    rw [hx,simplexBarycentricMap_single]
    constructor
    · intro u
      simp only [edgeSubdivisionMatrix,StdSimplex.weights_single,Finsupp.single_apply]
      by_cases hu : v=u <;> norm_num [hu]
    · intro f
      obtain ⟨a,b,hf⟩ : ∃ a b : V,f.1=s(a,b) := Sym2.ind (fun a b=>⟨a,b,rfl⟩) f.1
      have hab : a≠b := (show G.Adj a b by
        simpa only [hf,SimpleGraph.mem_edgeSet] using f.2).ne
      rw [hf,subdivisionEdgeCoordinate_mk]
      simp only [edgeSubdivisionMatrix,StdSimplex.weights_single,Finsupp.single_apply,reduceCtorEq]
      by_cases ha : v=a <;> by_cases hb : v=b <;> simp_all
  · obtain ⟨w,he⟩ := Sym2.mem_iff_exists.mp hve
    exact edgeSubdivision_pair_recovery G x.1 v w e he hs

/-- The actual geometric subdivision map is injective, including all
endpoint/midpoint boundary identifications. -/
theorem edgeSubdivisionRealizationMap_injective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Function.Injective (edgeSubdivisionRealizationMap G) := by
  intro x y h
  obtain ⟨hxV,hxE⟩ := edgeSubdivision_recovery G x
  obtain ⟨hyV,hyE⟩ := edgeSubdivision_recovery G y
  apply Subtype.ext
  apply StdSimplex.ext
  ext i
  cases i with
  | inl v => rw [hxV,hyV,h]
  | inr e => rw [hxE,hyE,h]

/-- A point of an original edge is covered by its heavier endpoint's
closed subdivided half-edge. -/
theorem edgeSubdivision_half_edge_preimage {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (y : geometricRealization (cliqueSkeleton G 1))
    (a b : V) (hab : G.Adj a b) (hs : y.1.weights.support⊆{a,b})
    (ha : (1:ℝ)/2≤y.1.weights a) :
    ∃ x,edgeSubdivisionRealizationMap G x=y := by
  classical
  let e : G.edgeSet := ⟨s(a,b),by simpa only [SimpleGraph.mem_edgeSet] using hab⟩
  have ht := simplex_pair_total y.1 a b hab.ne hs
  let z : StdSimplex ℝ (V⊕G.edgeSet) := StdSimplex.duple (.inl a) (.inr e)
    (s:=2*y.1.weights a-1) (t:=2*y.1.weights b) (by linarith)
    (mul_nonneg (by norm_num) (y.1.nonneg b)) (by linarith)
  have hz : z.weights.support⊆{Sum.inl a,Sum.inr e} := by
    intro i hi
    by_contra h
    have hi' : i≠Sum.inl a ∧ i≠Sum.inr e := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using h
    exact (Finsupp.mem_support_iff.mp hi) (by
        simp [z,StdSimplex.weights_duple,Ne.symm hi'.1,Ne.symm hi'.2])
  have hface : ({Sum.inl a,Sum.inr e}:Finset (V⊕G.edgeSet))∈
      cliqueComplex (edgeSubdivisionGraph G) := by
    refine ⟨by simp,?_⟩
    intro i hi j hj hij
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact False.elim (hij rfl)
    · exact Sym2.mem_mk_left a b
    · exact Sym2.mem_mk_left a b
    · exact False.elim (hij rfl)
  let x : geometricRealization (cliqueComplex (edgeSubdivisionGraph G)) :=
    ⟨z,((cliqueComplex (edgeSubdivisionGraph G)).isRelLowerSet_faces hface).2 hz z.support_weights_nonempty⟩
  refine ⟨x,?_⟩
  apply Subtype.ext
  apply StdSimplex.ext
  ext v
  change (simplexBarycentricMap (edgeSubdivisionMatrix G) z).weights v=y.1.weights v
  rw [edgeSubdivision_pair_image G z a b e rfl hz]
  have hza : z.weights (.inl a)=2*y.1.weights a-1 := by
    simp [z,StdSimplex.weights_duple]
  have hze : z.weights (.inr e)=2*y.1.weights b := by
    simp [z,StdSimplex.weights_duple]
  rw [hza,hze]
  by_cases hv : v=a
  · subst v
    simp only [ite_true]
    linarith
  · by_cases hvb : v=b
    · subst v
      simp only [hv,ite_false,ite_true]
      ring
    · have hzv : y.1.weights v=0 := Finsupp.notMem_support_iff.mp (fun h => by
        have hh := hs h
        simp [hv,hvb] at hh)
      simp [hv,hvb,hzv]

/-- Surjectivity is facewise subdivision of actual root edges, with isolated
original singleton vertices retained. -/
theorem edgeSubdivisionRealizationMap_surjective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Function.Surjective (edgeSubdivisionRealizationMap G) := by
  intro y
  have hcard : y.1.weights.support.card=1 ∨ y.1.weights.support.card=2 := by
    have hp := Finset.one_le_card.mpr y.1.support_weights_nonempty
    have hc := y.2.2.2
    omega
  rcases hcard with hc|hc
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
    have hy := simplex_eq_single_of_support_eq_singleton y.1 v hv
    refine ⟨realizationVertex (cliqueComplex (edgeSubdivisionGraph G)) (.inl v),?_⟩
    apply Subtype.ext
    change simplexBarycentricMap (edgeSubdivisionMatrix G) (StdSimplex.single (.inl v))=y.1
    rw [simplexBarycentricMap_single]
    exact hy.symm
  · obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hc
    have hG : G.Adj a b := y.2.2.1 (by simp [hs]) (by simp [hs]) hab
    have ht := simplex_pair_total y.1 a b hab (by rw [hs])
    rcases le_total (y.1.weights a) (y.1.weights b) with h|h
    · exact edgeSubdivision_half_edge_preimage G y b a hG.symm
        (by rw [hs,Finset.pair_comm]) (by linarith)
    · exact edgeSubdivision_half_edge_preimage G y a b hG
        (by rw [hs]) (by linarith)

/-- Actual finite graph subdivision is a homeomorphism to the root graph's
ONE-dimensional complex. This is independent of chordality/connectivity. -/
noncomputable def edgeSubdivisionHomeomorph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    geometricRealization (cliqueComplex (edgeSubdivisionGraph G)) ≃ₜ
      geometricRealization (cliqueSkeleton G 1) :=
  (Equiv.ofBijective (edgeSubdivisionRealizationMap G)
    ⟨edgeSubdivisionRealizationMap_injective G,edgeSubdivisionRealizationMap_surjective G⟩).toHomeomorphOfContinuousClosed
      (edgeSubdivisionRealizationMap G).continuous
        (edgeSubdivisionRealizationMap G).continuous.isClosedMap

end DaisyRips
