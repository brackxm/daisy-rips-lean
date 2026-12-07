/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BarycentricMap
import DaisyRips.Topology.ComplexCompact

open ContinuousMap Convexity Set

namespace DaisyRips

/-- The actual open-neighbor graph controls the one-complex at a root star. -/
abbrev rootStarNeighborGraph {V : Type*} (G : SimpleGraph V) (v : V) :=
  G.induce {u | G.Adj v u}

/-- A cone hub goes to the root vertex; a cone leaf goes to its edge midpoint. -/
noncomputable def rootStarVertexDistribution {V : Type*} (G : SimpleGraph V) (v : V) :
    Option {u // G.Adj v u} → StdSimplex ℝ V
  | none => StdSimplex.single v
  | some u => StdSimplex.duple v u.1 (s := (1:ℝ)/2) (t := (1:ℝ)/2)
      (by norm_num) (by norm_num) (by norm_num)

theorem rootStarVertexDistribution_support {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (q : Option {u // G.Adj v u}) :
    (rootStarVertexDistribution G v q).weights.support ⊆
      match q with | none => {v} | some u => {v,u.1} := by
  classical
  cases q with
  | none => simp [rootStarVertexDistribution,StdSimplex.weights_single]
  | some u =>
    intro w hw
    by_contra h
    have hwv : w ≠ v := by intro he; subst w; exact h (by simp)
    have hwu : w ≠ u.1 := by intro he; subst w; exact h (by simp)
    apply Finsupp.mem_support_iff.mp hw
    simp [rootStarVertexDistribution,StdSimplex.weights_duple,hwv,hwu]

/-- Cone faces map into actual root cliques of at most three vertices. -/
theorem rootStarCone_face {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (S : Finset (Option {u // G.Adj v u}))
    (hS : S ∈ abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1)) :
    ∃ T ∈ cliqueSkeleton G 2,
      ∀ q ∈ S, (rootStarVertexDistribution G v q).weights.support ⊆ T := by
  classical
  have hc := (coneOneSkeleton_face_iff (rootStarNeighborGraph G v) S).mp hS
  let T := insert v ((coneDrop S).image Subtype.val)
  have hT : T ∈ cliqueSkeleton G 2 := by
    refine ⟨Finset.insert_nonempty _ _,?_,?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl|ha
      · rcases Finset.mem_insert.mp hb with rfl|hb
        · exact False.elim (hab rfl)
        · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hb
          exact u.2
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact G.adj_symm u.2
        · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
          exact hc.2.1 hu hw (fun he => hab (congrArg Subtype.val he))
    · exact (Finset.card_insert_le _ _).trans (by
        have hi := Finset.card_image_le (s := coneDrop S) (f := Subtype.val)
        omega)
  refine ⟨T,hT,?_⟩
  intro q hq w hw
  have hh := rootStarVertexDistribution_support G v q hw
  cases q with
  | none => exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hh))
  | some u =>
    rcases Finset.mem_insert.mp hh with he|he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · have he' := Finset.mem_singleton.mp he
      rw [he']
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨u,(mem_coneDrop S u).mpr hq,rfl⟩))

/-- The continuous geometric corner map into the root clique two-skeleton.
This is an actual barycentric map, with no topological-model premise. -/
noncomputable def rootStarConeMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    C(geometricRealization (abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1)),
      geometricRealization (cliqueSkeleton G 2)) := by
  classical
  exact realizationBarycentricMap _ _ (rootStarVertexDistribution G v)
    (rootStarCone_face G v)

@[simp] theorem rootStarVertexDistribution_root {V : Type*} (G : SimpleGraph V) (v : V)
    (q : Option {u // G.Adj v u}) :
    (rootStarVertexDistribution G v q).weights v =
      match q with | none => 1 | some _ => (1:ℝ)/2 := by
  classical
  cases q with
  | none => simp [rootStarVertexDistribution,StdSimplex.weights_single]
  | some u =>
    have hne := G.ne_of_adj u.2
    simp [rootStarVertexDistribution,StdSimplex.weights_duple,hne]

@[simp] theorem rootStarVertexDistribution_neighbor {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    (u : {u // G.Adj v u}) (q : Option {u // G.Adj v u}) :
    (rootStarVertexDistribution G v q).weights u.1 =
      match q with | none => 0 | some w => if w=u then (1:ℝ)/2 else 0 := by
  classical
  have hne := G.ne_of_adj u.2
  cases q with
  | none => simp [rootStarVertexDistribution,StdSimplex.weights_single,hne.symm]
  | some w =>
    simp [rootStarVertexDistribution,StdSimplex.weights_duple,Finsupp.single_apply,hne.symm,
      Subtype.ext_iff,eq_comm]

@[simp] theorem rootStarConeMap_root {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (y : geometricRealization (abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1))) :
    (rootStarConeMap G v y).1.weights v = (1+y.1.weights none)/2 := by
  classical
  change (∑ q, y.1.weights q * (rootStarVertexDistribution G v q).weights v) = _
  rw [Fintype.sum_option]
  simp only [rootStarVertexDistribution_root,mul_one]
  rw [← Finset.sum_mul]
  have ht := simplexOption_sum_some y.1
  nlinarith

@[simp] theorem rootStarConeMap_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (y : geometricRealization (abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1)))
    (u : {u // G.Adj v u}) :
    (rootStarConeMap G v y).1.weights u.1 = y.1.weights (some u)/2 := by
  classical
  change (∑ q, y.1.weights q * (rootStarVertexDistribution G v q).weights u.1) = _
  rw [Fintype.sum_option]
  simp [rootStarVertexDistribution_neighbor,div_eq_mul_inv]

/-- The geometric corner map is an actual embedding, not just an equivalence
postulated on the corner's homotopy type. -/
theorem rootStarConeMap_injective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Function.Injective (rootStarConeMap G v) := by
  intro x y h
  apply Subtype.ext
  apply StdSimplex.ext
  ext q
  cases q with
  | none =>
    have hh := congrArg (fun z => z.1.weights v) h
    rw [rootStarConeMap_root,rootStarConeMap_root] at hh
    linarith
  | some u =>
    have hh := congrArg (fun z => z.1.weights u.1) h
    rw [rootStarConeMap_neighbor,rootStarConeMap_neighbor] at hh
    linarith

theorem isEmbedding_rootStarConeMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Topology.IsEmbedding (rootStarConeMap G v) :=
  ((rootStarConeMap G v).continuous.isClosedEmbedding (rootStarConeMap_injective G v)).isEmbedding

/-- At a positive root coordinate, every other active coordinate is a neighbor. -/
theorem rootSkeleton_nonadj_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : geometricRealization (cliqueSkeleton G 2))
    (hv : 0 < x.1.weights v) (w : V) (hne : w ≠ v) (hn : ¬ G.Adj v w) :
    x.1.weights w = 0 := by
  by_contra hw
  exact hn (x.2.2.1 (Finsupp.mem_support_iff.mpr (ne_of_gt hv))
    (Finsupp.mem_support_iff.mpr hw) hne.symm)

open scoped Classical in
theorem rootSkeleton_neighbor_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : geometricRealization (cliqueSkeleton G 2))
    (hv : 0 < x.1.weights v) :
    (∑ u : {u // G.Adj v u}, x.1.weights u.1) = 1 - x.1.weights v := by
  classical
  let S := Finset.univ.filter (G.Adj v)
  have hs : S ⊆ Finset.univ.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm,Finset.mem_univ _⟩
  have he : (∑ w ∈ S, x.1.weights w) = ∑ w ∈ Finset.univ.erase v, x.1.weights w := by
    apply Finset.sum_subset hs
    intro w hw hn
    exact rootSkeleton_nonadj_zero G v x hv w (Finset.mem_erase.mp hw).1
      (by intro ha; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
  rw [← Finset.sum_subtype S (by intro w; simp [S]) (fun w => x.1.weights w),he]
  have ht := Finset.sum_erase_add Finset.univ (fun w => x.1.weights w) (Finset.mem_univ v)
  rw [x.1.total_of_fintype] at ht
  linarith

/-- The actual inverse corner coordinates; no division at a pole is needed. -/
noncomputable def rootCornerToConeSimplex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : geometricRealization (cliqueSkeleton G 2))
    (hx : (1:ℝ)/2 ≤ x.1.weights v) : StdSimplex ℝ (Option {u // G.Adj v u}) := by
  classical
  let w : Option {u // G.Adj v u} → ℝ := fun q => match q with
    | none => 2*x.1.weights v-1
    | some u => 2*x.1.weights u.1
  refine ⟨Finsupp.equivFunOnFinite.symm w,?_,?_⟩
  · intro q
    cases q with
    | none => dsimp [w]; linarith
    | some u => exact mul_nonneg (by norm_num) (x.1.nonneg u.1)
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ q,w q)=1
    rw [Fintype.sum_option]
    dsimp [w]
    rw [← Finset.mul_sum,rootSkeleton_neighbor_sum G v x (by linarith)]
    ring

@[simp] theorem rootCornerToConeSimplex_none {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : geometricRealization (cliqueSkeleton G 2))
    (hx : (1:ℝ)/2 ≤ x.1.weights v) :
    (rootCornerToConeSimplex G v x hx).weights none=2*x.1.weights v-1 := rfl

@[simp] theorem rootCornerToConeSimplex_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : geometricRealization (cliqueSkeleton G 2))
    (hx : (1:ℝ)/2 ≤ x.1.weights v) (u : {u // G.Adj v u}) :
    (rootCornerToConeSimplex G v x hx).weights (some u)=2*x.1.weights u.1 := rfl

theorem rootCornerToConeSimplex_face {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : geometricRealization (cliqueSkeleton G 2))
    (hx : (1:ℝ)/2 ≤ x.1.weights v) :
    (rootCornerToConeSimplex G v x hx).weights.support ∈
      abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1) := by
  classical
  let S := coneDrop (rootCornerToConeSimplex G v x hx).weights.support
  have hv : v ∈ x.1.weights.support := Finsupp.mem_support_iff.mpr (by linarith)
  have he : S.image Subtype.val=x.1.weights.support.erase v := by
    ext w
    constructor
    · intro hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      have hu' := Finsupp.mem_support_iff.mp ((mem_coneDrop _ u).mp hu)
      rw [rootCornerToConeSimplex_some] at hu'
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj u.2).symm,
        Finsupp.mem_support_iff.mpr (by intro hz; simp [hz] at hu')⟩
    · intro hw
      obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
      have ha := x.2.2.1 hv hw hne.symm
      refine Finset.mem_image.mpr ⟨⟨w,ha⟩,?_,rfl⟩
      apply (mem_coneDrop _ _).mpr
      apply Finsupp.mem_support_iff.mpr
      rw [rootCornerToConeSimplex_some]
      exact mul_ne_zero (by norm_num) (Finsupp.mem_support_iff.mp hw)
  apply (coneOneSkeleton_face_iff _ _).mpr
  refine ⟨(rootCornerToConeSimplex G v x hx).support_weights_nonempty,?_,?_⟩
  · intro u hu w hw hne
    have hu' : u.1 ∈ x.1.weights.support := Finset.mem_of_mem_erase
      (he ▸ Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    have hw' : w.1 ∈ x.1.weights.support := Finset.mem_of_mem_erase
      (he ▸ Finset.mem_image.mpr ⟨w,hw,rfl⟩)
    exact x.2.2.1 hu' hw' (fun h => hne (Subtype.ext h))
  · change S.card ≤ 2
    have hi := Finset.card_image_of_injective S Subtype.val_injective
    rw [he,Finset.card_erase_of_mem hv] at hi
    have hc := x.2.2.2
    omega

theorem rootStarConeMap_nonadj_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (y : geometricRealization (abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1)))
    (w : V) (hw : w ≠ v) (hn : ¬G.Adj v w) :
    (rootStarConeMap G v y).1.weights w=0 := by
  classical
  change (∑ q,y.1.weights q * (rootStarVertexDistribution G v q).weights w)=0
  apply Finset.sum_eq_zero
  intro q _
  suffices hz : (rootStarVertexDistribution G v q).weights w=0 by rw [hz,mul_zero]
  cases q with
  | none => simp [rootStarVertexDistribution,StdSimplex.weights_single,hw]
  | some u =>
    have hwu : w ≠ u.1 := by intro he; exact hn (he.symm ▸ u.2)
    simp [rootStarVertexDistribution,StdSimplex.weights_duple,hw,hwu]

/-- Each actual closed corner is exactly a cone on the neighbor one-complex,
including isolated roots, whose corner is the retained apex alone. -/
theorem rootStarConeMap_range {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : Set.range (rootStarConeMap G v)=
      {x | (1:ℝ)/2 ≤ x.1.weights v} := by
  classical
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change (1:ℝ)/2 ≤ (rootStarConeMap G v y).1.weights v
    rw [rootStarConeMap_root]
    have hn : 0 ≤ y.1.weights none := y.1.nonneg none
    linarith only [hn]
  · intro hx
    change (1:ℝ)/2 ≤ x.1.weights v at hx
    let y : geometricRealization (abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1)) :=
      ⟨rootCornerToConeSimplex G v x hx,rootCornerToConeSimplex_face G v x hx⟩
    refine ⟨y,?_⟩
    apply Subtype.ext
    apply StdSimplex.ext
    ext w
    by_cases hw : w=v
    · subst w
      rw [rootStarConeMap_root]
      change (1+(2*x.1.weights v-1))/2=x.1.weights v
      ring
    · by_cases ha : G.Adj v w
      · rw [rootStarConeMap_neighbor G v y ⟨w,ha⟩]
        change (2*x.1.weights w)/2=x.1.weights w
        ring
      · rw [rootStarConeMap_nonadj_zero G v y w hw ha,
          rootSkeleton_nonadj_zero G v x (by linarith) w hw ha]

noncomputable def rootStarCornerHomeomorph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    geometricRealization (abstractConeComplex (cliqueSkeleton (rootStarNeighborGraph G v) 1)) ≃ₜ
      {x : geometricRealization (cliqueSkeleton G 2) | (1:ℝ)/2 ≤ x.1.weights v} :=
  (isEmbedding_rootStarConeMap G v).toHomeomorph |>.trans
    (Homeomorph.setCongr (rootStarConeMap_range G v))

end DaisyRips
