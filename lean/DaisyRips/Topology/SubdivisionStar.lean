/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.GraphSubdivision
import DaisyRips.Topology.LineSkeletonHomotopy

open Finset Set Convexity ContinuousMap SimpleGraph
open scoped Classical

namespace DaisyRips

abbrev SubdivisionStarEdge {V : Type*} (G : SimpleGraph V) (r : V) :=
  {e : G.edgeSet // r∈e.1}

/-- The actual subdivided spanning star, with original vertices retained. -/
def subdivisionStarGraph {V : Type*} (G : SimpleGraph V) (r : V) :
    SimpleGraph (V⊕SubdivisionStarEdge G r) where
  Adj x y := match x,y with
    | .inl v,.inr e => v∈e.1.1
    | .inr e,.inl v => v∈e.1.1
    | _,_ => False
  symm.symm x y h := by cases x <;> cases y <;> exact h
  loopless.irrefl x := by cases x <;> simp

/-- Every nonempty source face is a singleton original vertex or an actual
incidence edge; midpoint singletons choose the pivot as endpoint. -/
theorem subdivisionStar_face_cases {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) {S : Finset (V⊕SubdivisionStarEdge G r)}
    (hS : S∈cliqueComplex (subdivisionStarGraph G r)) :
    (∃ v : V,S={Sum.inl v}) ∨
      ∃ (v : V) (e : SubdivisionStarEdge G r),v∈e.1.1 ∧ S⊆{Sum.inl v,Sum.inr e} := by
  classical
  by_cases hr : ∃ e : SubdivisionStarEdge G r,Sum.inr e∈S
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
    · refine Or.inr ⟨r,e,e.2,?_⟩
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

theorem subdivisionStar_pair_face {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r v : V) (e : SubdivisionStarEdge G r) (hve : v∈e.1.1) :
    ({Sum.inl v,Sum.inr e}:Finset (V⊕SubdivisionStarEdge G r))∈
      cliqueComplex (subdivisionStarGraph G r) := by
  refine ⟨by simp,?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact False.elim (hxy rfl)
  · exact hve
  · exact hve
  · exact False.elim (hxy rfl)

/-- The actual pivot edge to a different original vertex. -/
noncomputable def subdivisionStarPivotEdge {V : Type*} (G : SimpleGraph V) (r : V)
    (hcl : G.IsClique Set.univ) (v : V) (hv : v≠r) : SubdivisionStarEdge G r :=
  ⟨⟨s(r,v),by simpa only [SimpleGraph.mem_edgeSet] using hcl (Set.mem_univ r) (Set.mem_univ v) hv.symm⟩,
    Sym2.mem_mk_left r v⟩

/-- First fold: move an outer original vertex to its own midpoint; fix the
pivot and every midpoint. -/
noncomputable def subdivisionStarFoldVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    V⊕SubdivisionStarEdge G r → V⊕SubdivisionStarEdge G r
  | .inl v => if hv : v=r then .inl r else .inr (subdivisionStarPivotEdge G r hcl v hv)
  | .inr e => .inr e

@[simp] theorem subdivisionStarFoldVertex_pivot {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    subdivisionStarFoldVertex G r hcl (.inl r)=.inl r := by
  simp [subdivisionStarFoldVertex]

@[simp] theorem subdivisionStarFoldVertex_midpoint {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) (e : SubdivisionStarEdge G r) :
    subdivisionStarFoldVertex G r hcl (.inr e)=.inr e := rfl

theorem subdivisionStarPivotEdge_eq_of_incident {V : Type*} (G : SimpleGraph V)
    (r : V) (hcl : G.IsClique Set.univ) (v : V) (hv : v≠r)
    (e : SubdivisionStarEdge G r) (hve : v∈e.1.1) :
    subdivisionStarPivotEdge G r hcl v hv=e := by
  apply Subtype.ext
  apply Subtype.ext
  exact ((Sym2.mem_and_mem_iff hv.symm).mp ⟨e.2,hve⟩).symm

/-- On an incidence edge, its outer endpoint folds within that same edge. -/
theorem subdivisionStarFold_outer_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ)
    (v : V) (e : SubdivisionStarEdge G r) (hve : v∈e.1.1) :
    subdivisionStarFoldVertex G r hcl (.inl v)∈
      ({Sum.inl v,Sum.inr e}:Finset (V⊕SubdivisionStarEdge G r)) := by
  by_cases hv : v=r
  · subst v
    simp
  · rw [subdivisionStarFoldVertex,dite_eq_right hv,
      subdivisionStarPivotEdge_eq_of_incident G r hcl v hv e hve]
    simp

/-- The folded incidence edge lies in its actual inner pivot edge. -/
theorem subdivisionStarFold_inner_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ)
    (v : V) (e : SubdivisionStarEdge G r) (hve : v∈e.1.1) :
    subdivisionStarFoldVertex G r hcl (.inl v)∈
      ({Sum.inl r,Sum.inr e}:Finset (V⊕SubdivisionStarEdge G r)) := by
  by_cases hv : v=r
  · subst v
    simp
  · rw [subdivisionStarFoldVertex,dite_eq_right hv,
      subdivisionStarPivotEdge_eq_of_incident G r hcl v hv e hve]
    simp

/-- Every face and its fold jointly lie in one actual source face; the
folded image can also be coned to the pivot in the actual graph. -/
theorem subdivisionStarFold_face_data {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ)
    (S : Finset (V⊕SubdivisionStarEdge G r))
    (hS : S∈cliqueComplex (subdivisionStarGraph G r)) :
    (∃ T∈cliqueComplex (subdivisionStarGraph G r),S⊆T ∧
      S.image (subdivisionStarFoldVertex G r hcl)⊆T) ∧
    insert (Sum.inl r) (S.image (subdivisionStarFoldVertex G r hcl))∈
      cliqueComplex (subdivisionStarGraph G r) := by
  classical
  rcases subdivisionStar_face_cases G r hS with ⟨v,rfl⟩|⟨v,e,hve,hsub⟩
  · by_cases hv : v=r
    · subst v
      constructor
      · refine ⟨{Sum.inl r},(cliqueComplex (subdivisionStarGraph G r)).singleton_mem _,
          Finset.Subset.refl _,?_⟩
        simpa only [Finset.image_singleton,subdivisionStarFoldVertex_pivot] using
          (Finset.Subset.refl ({Sum.inl r}:Finset (V⊕SubdivisionStarEdge G r)))
      · rw [Finset.image_singleton,subdivisionStarFoldVertex_pivot,
          Finset.insert_eq_of_mem (Finset.mem_singleton_self (Sum.inl r))]
        change ({Sum.inl r}:Finset (V⊕SubdivisionStarEdge G r))∈
          (cliqueComplex (subdivisionStarGraph G r)).faces
        exact (cliqueComplex (subdivisionStarGraph G r)).singleton_mem (.inl r)
    · let e := subdivisionStarPivotEdge G r hcl v hv
      have he : v∈e.1.1 := Sym2.mem_mk_right r v
      have hfold : subdivisionStarFoldVertex G r hcl (.inl v)=.inr e := by
        simp only [subdivisionStarFoldVertex,dite_eq_right hv,e]
      constructor
      · refine ⟨{Sum.inl v,Sum.inr e},subdivisionStar_pair_face G r v e he,by simp,?_⟩
        simp [hfold]
      · simpa only [Finset.image_singleton,hfold] using subdivisionStar_pair_face G r r e e.2
  · constructor
    · refine ⟨{Sum.inl v,Sum.inr e},subdivisionStar_pair_face G r v e hve,hsub,?_⟩
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      have ha' := hsub ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
      rcases ha' with rfl|rfl
      · exact subdivisionStarFold_outer_mem G r hcl v e hve
      · simp
    · apply ((cliqueComplex (subdivisionStarGraph G r)).isRelLowerSet_faces
        (subdivisionStar_pair_face G r r e e.2)).2 _ (Finset.insert_nonempty _ _)
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl|hz
      · simp
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
        have ha' := hsub ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
        rcases ha' with rfl|rfl
        · exact subdivisionStarFold_inner_mem G r hcl v e hve
        · simp

/-- The continuous realized first fold. -/
noncomputable def subdivisionStarFoldMap {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    C(geometricRealization (cliqueComplex (subdivisionStarGraph G r)),
      geometricRealization (cliqueComplex (subdivisionStarGraph G r))) :=
  realizationMap (subdivisionStarFoldVertex G r hcl) (by
    intro S hS
    obtain ⟨T,hT,_,hsub⟩ := (subdivisionStarFold_face_data G r hcl S hS).1
    exact ((cliqueComplex (subdivisionStarGraph G r)).isRelLowerSet_faces hT).2 hsub
      (Finset.image_nonempty.mpr hS.1))

/-- The first actual joint homotopy stays in the original incidence edge. -/
noncomputable def subdivisionStarFoldHomotopy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    Homotopy (ContinuousMap.id _) (subdivisionStarFoldMap G r hcl) := by
  let f : C(geometricRealization (cliqueComplex (subdivisionStarGraph G r)),
      StdSimplex ℝ (V⊕SubdivisionStarEdge G r)) := ⟨Subtype.val,continuous_subtype_val⟩
  let g : C(geometricRealization (cliqueComplex (subdivisionStarGraph G r)),
      StdSimplex ℝ (V⊕SubdivisionStarEdge G r)) :=
    ⟨fun x=>(subdivisionStarFoldMap G r hcl x).1,
      continuous_subtype_val.comp (subdivisionStarFoldMap G r hcl).continuous⟩
  let H := simplexSegmentHomotopy f g
  have hface (t : unitInterval) (x : geometricRealization (cliqueComplex (subdivisionStarGraph G r))) :
      (H (t,x)).weights.support∈cliqueComplex (subdivisionStarGraph G r) := by
    obtain ⟨T,hT,hx,hy⟩ := (subdivisionStarFold_face_data G r hcl x.1.weights.support x.2).1
    apply ((cliqueComplex (subdivisionStarGraph G r)).isRelLowerSet_faces hT).2 _
      (H (t,x)).support_weights_nonempty
    intro z hz
    have hz' := simplexSegment_support_subset t x.1 (subdivisionStarFoldMap G r hcl x).1 hz
    rcases Finset.mem_union.mp hz' with hz'|hz'
    · exact hx hz'
    · apply hy
      change z∈(StdSimplex.map (subdivisionStarFoldVertex G r hcl) x.1).weights.support at hz'
      rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg x.1.nonneg] at hz'
      exact hz'
  exact { toFun := fun p=>⟨H p,hface p.1 p.2⟩
          continuous_toFun := H.continuous.subtype_mk _
          map_zero_left := fun x=>Subtype.ext (H.map_zero_left x)
          map_one_left := fun x=>Subtype.ext (H.map_one_left x) }

/-- Second fold: cone the resulting inner star to the pivot. -/
noncomputable def subdivisionStarInnerHomotopy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    Homotopy (subdivisionStarFoldMap G r hcl)
      (ContinuousMap.const _ (realizationVertex (cliqueComplex (subdivisionStarGraph G r)) (.inl r))) :=
  realizationConeHomotopy _ (.inl r) (subdivisionStarFoldMap G r hcl) (by
    intro x
    change insert (Sum.inl r)
      (StdSimplex.map (subdivisionStarFoldVertex G r hcl) x.1).weights.support∈_
    rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg x.1.nonneg]
    exact (subdivisionStarFold_face_data G r hcl x.1.weights.support x.2).2)

/-- Explicit two-stage contraction of the actual subdivided spanning star. -/
noncomputable def subdivisionStarContraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    Homotopy (ContinuousMap.id (geometricRealization (cliqueComplex (subdivisionStarGraph G r))))
      (ContinuousMap.const _ (realizationVertex (cliqueComplex (subdivisionStarGraph G r)) (.inl r))) :=
  (subdivisionStarFoldHomotopy G r hcl).trans (subdivisionStarInnerHomotopy G r hcl)

theorem subdivisionStar_contractible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    ContractibleSpace (geometricRealization (cliqueComplex (subdivisionStarGraph G r))) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨realizationVertex (cliqueComplex (subdivisionStarGraph G r)) (.inl r),
      ⟨subdivisionStarContraction G r hcl⟩⟩

end DaisyRips
