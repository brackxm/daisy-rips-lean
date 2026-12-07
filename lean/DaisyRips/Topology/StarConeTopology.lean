/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SkeletonCone
import DaisyRips.Topology.StarConeScalar

open ContinuousMap Convexity Finset SimpleGraph
open scoped Classical

namespace DaisyRips

section StarConeTopology

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def starConeProjectionSimplex (K : SimpleGraph V) (x : StdSimplex ℝ V) : StdSimplex ℝ (Option V) := by
  classical
  let w : Option V→ℝ := fun q => match q with
    | none => 1-∑ v,starConeLeaf K (fun v => x.weights v) v
    | some v => starConeLeaf K (fun v => x.weights v) v
  refine ⟨Finsupp.equivFunOnFinite.symm w,?_,?_⟩
  · intro q
    cases q with
    | none =>
      have h := starConeLeaf_sum_le K (fun v => x.weights v) x.nonneg
      rw [x.total_of_fintype] at h
      exact sub_nonneg.mpr h
    | some v => exact starConeLeaf_nonneg K _ v
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ q,w q)=1
    rw [Fintype.sum_option]
    dsimp [w]
    ring

@[simp] theorem starConeProjectionSimplex_some (K : SimpleGraph V) (x : StdSimplex ℝ V) (v : V) :
    (starConeProjectionSimplex K x).weights (some v)=starConeLeaf K (fun v => x.weights v) v := rfl

@[simp] theorem starConeProjectionSimplex_none (K : SimpleGraph V) (x : StdSimplex ℝ V) :
    (starConeProjectionSimplex K x).weights none=1-∑ v,starConeLeaf K (fun v => x.weights v) v := rfl

theorem starConeProjectionSimplex_drop_support (K : SimpleGraph V) (x : StdSimplex ℝ V) :
    coneDrop (starConeProjectionSimplex K x).weights.support=starConeLeafSupport K (fun v => x.weights v) := by
  ext v
  rw [mem_coneDrop,Finsupp.mem_support_iff,starConeProjectionSimplex_some,mem_starConeLeafSupport]
  constructor
  · intro h
    exact lt_of_le_of_ne (starConeLeaf_nonneg K _ v) h.symm
  · exact ne_of_gt

theorem starConeProjectionSimplex_face (K : SimpleGraph V) (x : StdSimplex ℝ V) :
    (starConeProjectionSimplex K x).weights.support∈abstractConeComplex (cliqueSkeleton K 1) := by
  apply (coneOneSkeleton_face_iff K _).mpr
  refine ⟨(starConeProjectionSimplex K x).support_weights_nonempty,?_,?_⟩
  · rw [starConeProjectionSimplex_drop_support]
    intro v hv w hw hvw
    exact starConeLeafSupport_clique K _ hv hw hvw
  · rw [starConeProjectionSimplex_drop_support]
    exact starConeLeafSupport_card_le_two K _

omit [Fintype V] [DecidableEq V] in
theorem continuous_simplexWeights : Continuous (fun x : StdSimplex ℝ V => (fun v => x.weights v)) := by
  apply continuous_pi
  intro v
  exact StdSimplex.continuous_weights_apply ℝ v

theorem continuous_starConeProjectionSimplex (K : SimpleGraph V) : Continuous (starConeProjectionSimplex K) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Option V)).continuous_iff.mpr
  apply continuous_pi
  intro q
  cases q with
  | none =>
    change Continuous (fun x : StdSimplex ℝ V => 1-∑ v,starConeLeaf K (fun v => x.weights v) v)
    exact continuous_const.sub (continuous_finsetSum Finset.univ (fun v _ =>
      (continuous_starConeLeaf K v).comp continuous_simplexWeights))
  | some v => exact (continuous_starConeLeaf K v).comp continuous_simplexWeights

/-- Actual finite-max projection into the cone on the graph one-complex. -/
noncomputable def starConeProjection (K : SimpleGraph V) :
    C(StdSimplex ℝ V,geometricRealization (abstractConeComplex (cliqueSkeleton K 1))) :=
  ⟨fun x => ⟨starConeProjectionSimplex K x,starConeProjectionSimplex_face K x⟩,
    (continuous_starConeProjectionSimplex K).subtype_mk _⟩

noncomputable def starConeBaseInclusion (K : SimpleGraph V) :
    C(geometricRealization (cliqueSkeleton K 1),geometricRealization (abstractConeComplex (cliqueSkeleton K 1))) :=
  realizationMap Option.some (fun S hS => (abstractConeComplex_some_face_iff _ S).mpr hS)

omit [Fintype V] in
@[simp] theorem starConeBaseInclusion_some (K : SimpleGraph V)
    (x : geometricRealization (cliqueSkeleton K 1)) (v : V) :
    (starConeBaseInclusion K x).1.weights (some v)=x.1.weights v := by
  change (StdSimplex.map Option.some x.1).weights (some v)=_
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective (Option.some_injective V) x.1.weights v

omit [Fintype V] in
@[simp] theorem starConeBaseInclusion_none (K : SimpleGraph V)
    (x : geometricRealization (cliqueSkeleton K 1)) : (starConeBaseInclusion K x).1.weights none=0 := by
  change (StdSimplex.map Option.some x.1).weights none=0
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- Every actual graph point is fixed at the cone base. -/
theorem starConeProjection_base (K : SimpleGraph V) (x : geometricRealization (cliqueSkeleton K 1)) :
    starConeProjection K x.1=starConeBaseInclusion K x := by
  have hl (v : V) : starConeLeaf K (fun v => x.1.weights v) v=x.1.weights v :=
    starConeLeaf_eq_self K _ x.1.weights.support x.2.2.2 x.2.2.1 x.1.nonneg
      (fun v hv => Finsupp.notMem_support_iff.mp hv) v
  apply Subtype.ext
  apply StdSimplex.ext
  ext q
  cases q with
  | some v => exact (hl v).trans (starConeBaseInclusion_some K x v).symm
  | none =>
    change 1-(∑ v,starConeLeaf K (fun v => x.1.weights v) v)=_
    simp_rw [hl]
    rw [x.1.total_of_fintype,starConeBaseInclusion_none]
    ring

noncomputable def starConeSpreadSimplex [Nonempty V] (y : StdSimplex ℝ (Option V)) : StdSimplex ℝ V := by
  classical
  let n : ℝ := Fintype.card V
  have hn : n≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w : V→ℝ := fun v => y.weights (some v)+y.weights none/n
  refine ⟨Finsupp.equivFunOnFinite.symm w,?_,?_⟩
  · intro v
    exact add_nonneg (y.nonneg (some v)) (div_nonneg (y.nonneg none) (Nat.cast_nonneg _))
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ v,w v)=1
    dsimp [w]
    rw [Finset.sum_add_distrib,simplexOption_sum_some]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (1-y.weights none)+n*(y.weights none/n)=1
    rw [mul_div_cancel₀ _ hn]
    ring

omit [DecidableEq V] in
@[simp] theorem starConeSpreadSimplex_weights [Nonempty V] (y : StdSimplex ℝ (Option V)) (v : V) :
    (starConeSpreadSimplex y).weights v=y.weights (some v)+y.weights none/(Fintype.card V : ℝ) := rfl

omit [DecidableEq V] in
theorem continuous_starConeSpreadSimplex [Nonempty V] : Continuous (starConeSpreadSimplex (V:=V)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
  apply continuous_pi
  intro v
  change Continuous (fun y : StdSimplex ℝ (Option V) => y.weights (some v)+y.weights none/(Fintype.card V : ℝ))
  exact (StdSimplex.continuous_weights_apply ℝ (some v)).add
    ((StdSimplex.continuous_weights_apply ℝ none).div_const _)

/-- Actual reverse map: spread the cone-hub mass uniformly over the old simplex. -/
noncomputable def starConeSpread [Nonempty V] (K : SimpleGraph V) :
    C(geometricRealization (abstractConeComplex (cliqueSkeleton K 1)),StdSimplex ℝ V) :=
  ⟨fun y => starConeSpreadSimplex y.1,continuous_starConeSpreadSimplex.comp continuous_subtype_val⟩

@[simp] theorem starConeSpread_base [Nonempty V] (K : SimpleGraph V)
    (x : geometricRealization (cliqueSkeleton K 1)) : starConeSpread K (starConeBaseInclusion K x)=x.1 := by
  apply StdSimplex.ext
  ext v
  change (starConeBaseInclusion K x).1.weights (some v)+
    (starConeBaseInclusion K x).1.weights none/(Fintype.card V : ℝ)=x.1.weights v
  rw [starConeBaseInclusion_some,starConeBaseInclusion_none]
  simp

/-- At least three vertices make the reverse composite exactly identity,
including the apex, by the proved uniform-shift scalar identity. -/
theorem starConeProjection_spread [Nonempty V] (K : SimpleGraph V) (hV : 3≤Fintype.card V)
    (y : geometricRealization (abstractConeComplex (cliqueSkeleton K 1))) :
    starConeProjection K (starConeSpread K y)=y := by
  let σ := coneDrop y.1.weights.support
  have hface := (coneOneSkeleton_face_iff K _).mp y.2
  have hl (v : V) : starConeLeaf K (fun w => (starConeSpread K y).weights w) v=y.1.weights (some v) := by
    have hh := starConeLeaf_shift_eq K (fun v => y.1.weights (some v)) σ hface.2.2 hface.2.1
      (fun v => y.1.nonneg (some v)) (by
        intro v hv
        apply Finsupp.notMem_support_iff.mp
        exact fun h => hv ((mem_coneDrop _ v).mpr h))
      (div_nonneg (y.1.nonneg none) (Nat.cast_nonneg (Fintype.card V))) hV v
    change starConeLeaf K (fun w => y.1.weights (some w)+y.1.weights none/(Fintype.card V : ℝ)) v=_
    simpa only [add_comm] using hh
  apply Subtype.ext
  apply StdSimplex.ext
  ext q
  cases q with
  | some v => exact hl v
  | none =>
    change 1-(∑ v,starConeLeaf K (fun w => (starConeSpread K y).weights w) v)=y.1.weights none
    simp_rw [hl]
    rw [simplexOption_sum_some]
    ring

/-- Continuous affine interpolation in the actual finite standard simplex. -/
noncomputable def simplexSegment (t : unitInterval) (x y : StdSimplex ℝ V) : StdSimplex ℝ V :=
  convexCombPair (1-(t:ℝ)) (t:ℝ) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _) x y

omit [DecidableEq V] in
theorem continuous_simplexSegment :
    Continuous (fun z : unitInterval × (StdSimplex ℝ V × StdSimplex ℝ V) => simplexSegment z.1 z.2.1 z.2.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
  apply continuous_pi
  intro v
  simp only [Function.comp_def,simplexSegment,StdSimplex.weights_convexCombPair,
    Finsupp.coe_add,Pi.add_apply,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
  fun_prop

noncomputable def simplexSegmentHomotopy {X : Type*} [TopologicalSpace X]
    (f g : C(X,StdSimplex ℝ V)) : Homotopy f g where
  toFun z := simplexSegment z.1 (f z.2) (g z.2)
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
    apply continuous_pi
    intro v
    simp only [Function.comp_def,simplexSegment,StdSimplex.weights_convexCombPair,
      Finsupp.coe_add,Pi.add_apply,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
    have ct : Continuous (fun z : unitInterval × X => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
    have cf : Continuous (fun z : unitInterval × X => (f z.2).weights v) :=
      (StdSimplex.continuous_weights_apply ℝ v).comp (f.continuous.comp continuous_snd)
    have cg : Continuous (fun z : unitInterval × X => (g z.2).weights v) :=
      (StdSimplex.continuous_weights_apply ℝ v).comp (g.continuous.comp continuous_snd)
    exact ((continuous_const.sub ct).mul cf).add (ct.mul cg)
  map_zero_left x := by simp [simplexSegment,convexCombPair_one]
  map_one_left x := by simp [simplexSegment,convexCombPair_zero]

noncomputable def starConeLeftHomotopy [Nonempty V] (K : SimpleGraph V) :
    Homotopy ((starConeSpread K).comp (starConeProjection K)) (ContinuousMap.id (StdSimplex ℝ V)) :=
  simplexSegmentHomotopy ((starConeSpread K).comp (starConeProjection K)) (ContinuousMap.id _)

/-- The left inverse homotopy fixes the entire actual one-dimensional graph
complex, as required for later relative gluing. -/
theorem starConeLeftHomotopy_base [Nonempty V] (K : SimpleGraph V)
    (t : unitInterval) (x : geometricRealization (cliqueSkeleton K 1)) :
    starConeLeftHomotopy K (t,x.1)=x.1 := by
  change simplexSegment t (starConeSpread K (starConeProjection K x.1)) x.1=x.1
  rw [starConeProjection_base,starConeSpread_base]
  simp [simplexSegment,convexCombPair_same]

/-- Explicit relative star-simplex replacement for at least three vertices.
Both maps and the source homotopy fix the entire graph one-complex, and the
reverse composite is exactly identity. No model/nerve/collapse assumption. -/
noncomputable def starConeRelativeHomotopyEquiv [Nonempty V] (K : SimpleGraph V)
    (hV : 3≤Fintype.card V) : StdSimplex ℝ V ≃ₕ
      geometricRealization (abstractConeComplex (cliqueSkeleton K 1)) where
  toFun := starConeProjection K
  invFun := starConeSpread K
  left_inv := ⟨starConeLeftHomotopy K⟩
  right_inv := by
    have h : (starConeProjection K).comp (starConeSpread K)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      exact starConeProjection_spread K hV
    rw [h]

omit [Fintype V] in
/-- A convex simplex segment introduces no vertices outside its two supports. -/
theorem simplexSegment_support_subset (t : unitInterval) (x y : StdSimplex ℝ V) :
    (simplexSegment t x y).weights.support⊆x.weights.support∪y.weights.support := by
  rw [simplexSegment,StdSimplex.weights_convexCombPair]
  exact Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)

/-- Mixing an original old leaf with a projected leaf cannot create a nonedge:
new positivity would force that new leaf into the old clique already. -/
theorem starConeSpread_cross_clique [Nonempty V] (K : SimpleGraph V)
    (y : geometricRealization (abstractConeComplex (cliqueSkeleton K 1)))
    {v w : V} (hv : v∈coneDrop y.1.weights.support)
    (hw : w∈coneDrop (starConeProjection K (starConeSpread K y)).1.weights.support)
    (hvw : v≠w) : K.Adj v w := by
  by_contra hn
  have hvnz : y.1.weights (some v)≠0 := Finsupp.mem_support_iff.mp ((mem_coneDrop _ v).mp hv)
  have hvpos : 0<y.1.weights (some v) := lt_of_le_of_ne (y.1.nonneg _) hvnz.symm
  change w∈coneDrop (starConeProjectionSimplex K (starConeSpread K y)).weights.support at hw
  rw [starConeProjectionSimplex_drop_support,mem_starConeLeafSupport] at hw
  have hnew := (starConeLeaf_pos_iff K _ w).mp hw
  have hbound := starConeThreshold_nonadj K (fun v => (starConeSpread K y).weights v)
    hvw (fun h => hn h.symm)
  have hlt : (starConeSpread K y).weights v<(starConeSpread K y).weights w := lt_of_le_of_lt hbound hnew
  change y.1.weights (some v)+y.1.weights none/(Fintype.card V : ℝ)<
    y.1.weights (some w)+y.1.weights none/(Fintype.card V : ℝ) at hlt
  have hwpos : 0<y.1.weights (some w) := by linarith
  have hwold : w∈coneDrop y.1.weights.support :=
    (mem_coneDrop _ w).mpr (Finsupp.mem_support_iff.mpr (ne_of_gt hwpos))
  exact hn (((coneOneSkeleton_face_iff K _).mp y.2).2.1 hv hwold hvw)

/-- The union of the original and projected old supports is still an edge or
vertex. Large cardinality uses the exact inverse, small cardinality uses the
ambient bound; the clique argument is uniform. -/
theorem starConeSpread_union_face [Nonempty V] (K : SimpleGraph V)
    (y : geometricRealization (abstractConeComplex (cliqueSkeleton K 1))) :
    K.IsClique ((coneDrop y.1.weights.support∪coneDrop
      (starConeProjection K (starConeSpread K y)).1.weights.support : Finset V) : Set V) ∧
      (coneDrop y.1.weights.support∪coneDrop
        (starConeProjection K (starConeSpread K y)).1.weights.support).card≤2 := by
  have hOld := (coneOneSkeleton_face_iff K _).mp y.2
  have hNew := (coneOneSkeleton_face_iff K _).mp (starConeProjection K (starConeSpread K y)).2
  constructor
  · intro v hv w hw hvw
    rcases Finset.mem_union.mp hv with hv|hv <;> rcases Finset.mem_union.mp hw with hw|hw
    · exact hOld.2.1 hv hw hvw
    · exact starConeSpread_cross_clique K y hv hw hvw
    · exact (starConeSpread_cross_clique K y hw hv hvw.symm).symm
    · exact hNew.2.1 hv hw hvw
  · by_cases hV : 3≤Fintype.card V
    · rw [starConeProjection_spread K hV y,Finset.union_self]
      exact hOld.2.2
    · exact (Finset.card_le_univ _).trans (by omega)

/-- The actual target affine segment stays in the cone on the graph complex
for every nonempty finite vertex type, including the one/two-vertex cases. -/
theorem starConeRightSegment_face [Nonempty V] (K : SimpleGraph V)
    (y : geometricRealization (abstractConeComplex (cliqueSkeleton K 1))) (t : unitInterval) :
    (simplexSegment t (starConeProjection K (starConeSpread K y)).1 y.1).weights.support∈
      abstractConeComplex (cliqueSkeleton K 1) := by
  have hUnion := starConeSpread_union_face K y
  have hsub : coneDrop (simplexSegment t (starConeProjection K (starConeSpread K y)).1 y.1).weights.support⊆
      coneDrop y.1.weights.support∪coneDrop (starConeProjection K (starConeSpread K y)).1.weights.support := by
    intro v hv
    have h := simplexSegment_support_subset t (starConeProjection K (starConeSpread K y)).1 y.1
      ((mem_coneDrop _ v).mp hv)
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union.mpr (Or.inr ((mem_coneDrop _ v).mpr h))
    · exact Finset.mem_union.mpr (Or.inl ((mem_coneDrop _ v).mpr h))
  exact (coneOneSkeleton_face_iff K _).mpr
    ⟨(simplexSegment t _ _).support_weights_nonempty,hUnion.1.subset hsub,
      (Finset.card_le_card hsub).trans hUnion.2⟩

/-- The second actual inverse homotopy, relative to the entire graph base. -/
noncomputable def starConeRightHomotopy [Nonempty V] (K : SimpleGraph V) :
    Homotopy ((starConeProjection K).comp (starConeSpread K))
      (ContinuousMap.id (geometricRealization (abstractConeComplex (cliqueSkeleton K 1)))) := by
  let P : C(geometricRealization (abstractConeComplex (cliqueSkeleton K 1)),StdSimplex ℝ (Option V)) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  let H := simplexSegmentHomotopy (P.comp ((starConeProjection K).comp (starConeSpread K))) P
  let D : C(unitInterval × geometricRealization (abstractConeComplex (cliqueSkeleton K 1)),
      geometricRealization (abstractConeComplex (cliqueSkeleton K 1))) :=
    ⟨fun z => ⟨H z,starConeRightSegment_face K z.2 z.1⟩,H.continuous.subtype_mk _⟩
  refine ⟨D,?_,?_⟩
  · intro y
    apply Subtype.ext
    exact H.map_zero_left y
  · intro y
    apply Subtype.ext
    exact H.map_one_left y

theorem starConeRightHomotopy_base [Nonempty V] (K : SimpleGraph V)
    (t : unitInterval) (x : geometricRealization (cliqueSkeleton K 1)) :
    starConeRightHomotopy K (t,starConeBaseInclusion K x)=starConeBaseInclusion K x := by
  apply Subtype.ext
  change simplexSegment t (starConeProjection K (starConeSpread K (starConeBaseInclusion K x))).1
    (starConeBaseInclusion K x).1=(starConeBaseInclusion K x).1
  rw [starConeSpread_base,starConeProjection_base]
  simp [simplexSegment,convexCombPair_same]

/-- Full relative star replacement, for every nonempty finite vertex set.
Both actual inverse homotopies fix the graph one-complex at every time. -/
noncomputable def starConeRelativeHomotopyEquiv_nonempty [Nonempty V] (K : SimpleGraph V) :
    StdSimplex ℝ V ≃ₕ geometricRealization (abstractConeComplex (cliqueSkeleton K 1)) where
  toFun := starConeProjection K
  invFun := starConeSpread K
  left_inv := ⟨starConeLeftHomotopy K⟩
  right_inv := ⟨starConeRightHomotopy K⟩

end StarConeTopology

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def faceMinimum (U : Finset V) (hne : U.Nonempty) (x : StdSimplex ℝ V) : ℝ :=
  U.inf' hne x.weights

omit [Fintype V] [DecidableEq V] in
private theorem faceMinimum_nonneg (U : Finset V) (hne : U.Nonempty) (x : StdSimplex ℝ V) :
    0 ≤ faceMinimum U hne x := Finset.le_inf' _ _ (fun v _ => x.nonneg v)

omit [Fintype V] [DecidableEq V] in
private theorem faceMinimum_eq_zero {U : Finset V} (hne : U.Nonempty) (x : StdSimplex ℝ V)
    (h : ¬ U ⊆ x.weights.support) : faceMinimum U hne x = 0 := by
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp h
  exact le_antisymm ((Finset.inf'_le _ hv).trans_eq (Finsupp.notMem_support_iff.mp hv'))
    (faceMinimum_nonneg U hne x)

private def faceTransferWeight (U : Finset V) (hne : U.Nonempty) (c : V)
    (x : StdSimplex ℝ V) (v : V) : ℝ :=
  x.weights v - (if v ∈ U then faceMinimum U hne x else 0) +
    (if v = c then (U.card : ℝ) * faceMinimum U hne x else 0)

private def faceTransfer (U : Finset V) (hne : U.Nonempty) (c : V)
    (x : StdSimplex ℝ V) : StdSimplex ℝ V := by
  refine ⟨Finsupp.equivFunOnFinite.symm (faceTransferWeight U hne c x), ?_, ?_⟩
  · intro v
    change 0 ≤ faceTransferWeight U hne c x v
    apply add_nonneg
    · apply sub_nonneg.mpr
      split
      · exact Finset.inf'_le _ ‹v ∈ U›
      · exact x.nonneg v
    · split
      · exact mul_nonneg (Nat.cast_nonneg _) (faceMinimum_nonneg _ _ _)
      · exact le_rfl
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ v, faceTransferWeight U hne c x v) = 1
    have hsum : (∑ v, if v ∈ U then faceMinimum U hne x else 0) =
        (U.card : ℝ) * faceMinimum U hne x := by
      rw [← Finset.sum_filter]
      simp
    simp only [faceTransferWeight, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      StdSimplex.total_of_fintype, hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private theorem faceTransfer_eq_self {U : Finset V} (hne : U.Nonempty) (c : V) (x : StdSimplex ℝ V)
    (h : ¬ U ⊆ x.weights.support) : faceTransfer U hne c x = x := by
  apply StdSimplex.ext
  ext v
  change faceTransferWeight U hne c x v = _
  simp [faceTransferWeight, faceMinimum_eq_zero hne x h]

private theorem faceTransfer_support (U : Finset V) (hne : U.Nonempty) (c : V) (x : StdSimplex ℝ V) :
    (faceTransfer U hne c x).weights.support ⊆ insert c x.weights.support := by
  intro v hv
  by_contra hn
  have hvc : v ≠ c := fun he => hn (he ▸ mem_insert_self _ _)
  have hvx : v ∉ x.weights.support := fun hb => hn (mem_insert_of_mem hb)
  apply Finsupp.mem_support_iff.mp hv
  change faceTransferWeight U hne c x v = 0
  by_cases hvU : v ∈ U
  · have hm := faceMinimum_eq_zero hne x (fun h => hvx (h hvU))
    simp [faceTransferWeight, Finsupp.notMem_support_iff.mp hvx, hm]
  · simp [faceTransferWeight, Finsupp.notMem_support_iff.mp hvx, hvU, hvc]

private theorem faceTransfer_omits_face {U : Finset V} (hne : U.Nonempty) {c : V} (hc : c ∉ U)
    (x : StdSimplex ℝ V) : ¬ U ⊆ (faceTransfer U hne c x).weights.support := by
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_inf' hne x.weights
  intro h
  apply Finsupp.mem_support_iff.mp (h hv)
  change faceTransferWeight U hne c x v = 0
  have hvc : v ≠ c := fun eq => hc (eq ▸ hv)
  simp [faceTransferWeight, faceMinimum, hv, hvc, he]

private theorem continuous_faceTransfer (U : Finset V) (hne : U.Nonempty) (c : V) :
    Continuous (faceTransfer U hne c) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous_iff.mpr
  apply continuous_pi
  intro v
  have hm : Continuous (faceMinimum U hne : StdSimplex ℝ V → ℝ) :=
    Continuous.finset_inf'_apply hne fun i _ => StdSimplex.continuous_weights_apply ℝ i
  change Continuous (fun x => faceTransferWeight U hne c x v)
  have htake : Continuous (fun x => if v ∈ U then faceMinimum U hne x else 0) := by
    by_cases hv : v ∈ U
    · simpa only [hv, ite_true] using hm
    · simpa only [hv, ite_false] using (continuous_const : Continuous (fun _ : StdSimplex ℝ V => (0 : ℝ)))
  have hgive : Continuous (fun x => if v = c then (U.card : ℝ) * faceMinimum U hne x else 0) := by
    by_cases hv : v = c
    · simpa only [hv, ite_true] using hm.const_mul (U.card : ℝ)
    · simpa only [hv, ite_false] using (continuous_const : Continuous (fun _ : StdSimplex ℝ V => (0 : ℝ)))
  exact ((StdSimplex.continuous_weights_apply ℝ v).sub htake).add hgive

/-- The subspace of a realization with supports satisfying the specified
face predicate. This allows vertex-deleting subfamilies on the same ambient
vertex type. -/
abbrev realizationOnFaces (K : AbstractSimplicialComplex V) (P : Finset V → Prop) :=
  {x : geometricRealization K // P x.val.weights.support}

omit [Fintype V] in
/-- A hereditary face condition containing all singletons gives a subcomplex
on the same vertex type. -/
def faceRestrictedComplex (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (hs : ∀ v, P {v}) : AbstractSimplicialComplex V where
  faces := {F | F ∈ K ∧ P F}
  isRelLowerSet_faces := fun _ h =>
    ⟨(K.isRelLowerSet_faces h.1).1, fun _ hTF hn =>
      ⟨(K.isRelLowerSet_faces h.1).2 hTF hn, hP h.1 h.2 hTF hn⟩⟩
  singleton_mem := fun v => ⟨K.singleton_mem v, hs v⟩

omit [Fintype V] in
/-- A face-restricted complex realizes to the corresponding support subspace. -/
def faceRestrictedComplexRealizationHomeomorph (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (hs : ∀ v, P {v}) :
    geometricRealization (faceRestrictedComplex K P hP hs) ≃ₜ realizationOnFaces K P :=
  ⟨⟨fun x => ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩, fun x => ⟨x.val.val, x.val.prop, x.prop⟩,
      fun _ => rfl, fun _ => rfl⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- Restrict a realized complex isomorphism to matching face conditions. -/
noncomputable def realizationOnFacesHomeomorphOfIso {W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (e : AbstractComplexIso K L) (P : Finset V → Prop) (Q : Finset W → Prop)
    (he : ∀ F, P F ↔ Q (F.image e.toEquiv)) :
    realizationOnFaces K P ≃ₜ realizationOnFaces L Q := by
  apply (realizationHomeomorphOfIso e).subtype
  intro x
  change P x.val.weights.support ↔ Q (x.val.map e.toEquiv).weights.support
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.nonneg]
  exact he _

/-- Remove the faces containing `U` by sliding its least barycentric weight
from every vertex of `U` to a common cone vertex. -/
def realizationFaceRemovalEquiv (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hlower : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T) {U : Finset V}
    (hne : U.Nonempty) {c : V} (hc : c ∉ U)
    (hcone : ∀ ⦃F⦄, F ∈ K → P F → U ⊆ F → insert c F ∈ K ∧ P (insert c F)) :
    realizationOnFaces K P ≃ₕ realizationOnFaces K (fun S => P S ∧ ¬ U ⊆ S) := by
  let X := realizationOnFaces K P
  let Y := realizationOnFaces K (fun S => P S ∧ ¬ U ⊆ S)
  let fold (x : X) := faceTransfer U hne c x.val.val
  have hUnion (x : X) : let S := x.val.val.weights.support ∪ (fold x).weights.support
      S ∈ K ∧ P S := by
    change x.val.val.weights.support ∪ (fold x).weights.support ∈ K ∧
      P (x.val.val.weights.support ∪ (fold x).weights.support)
    by_cases h : U ⊆ x.val.val.weights.support
    · obtain ⟨hF, hP⟩ := hcone x.val.prop x.prop h
      have hs := Finset.union_subset (Finset.subset_insert c x.val.val.weights.support)
        (faceTransfer_support U hne c x.val.val)
      have hn : (x.val.val.weights.support ∪ (fold x).weights.support).Nonempty :=
        x.val.val.support_weights_nonempty.mono Finset.subset_union_left
      exact ⟨(K.isRelLowerSet_faces hF).2 hs hn, hlower hF hP hs hn⟩
    · change x.val.val.weights.support ∪ (faceTransfer U hne c x.val.val).weights.support ∈ K ∧
        P (x.val.val.weights.support ∪ (faceTransfer U hne c x.val.val).weights.support)
      rw [faceTransfer_eq_self hne c x.val.val h, union_idempotent]
      exact ⟨x.val.prop, x.prop⟩
  have hFold (x : X) : (fold x).weights.support ∈ K ∧ P (fold x).weights.support := by
    obtain ⟨hF, hP⟩ := hUnion x
    have hn := (fold x).support_weights_nonempty
    exact ⟨(K.isRelLowerSet_faces hF).2 Finset.subset_union_right hn,
      hlower hF hP Finset.subset_union_right hn⟩
  have hval : Continuous (fun x : X => x.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have hfold : Continuous fold := (continuous_faceTransfer U hne c).comp hval
  let f : C(X, Y) := ⟨fun x => ⟨⟨fold x, (hFold x).1⟩, (hFold x).2,
    faceTransfer_omits_face hne hc x.val.val⟩, (hfold.subtype_mk _).subtype_mk _⟩
  let g : C(Y, X) := ⟨fun y => ⟨y.val, y.prop.1⟩, continuous_subtype_val.subtype_mk _⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
  · let h := simplexSegmentHomotopy (⟨fun x => x.val.val, hval⟩ : C(X, StdSimplex ℝ V)) ⟨fold, hfold⟩
    have hface (tx : unitInterval × X) : (h tx).weights.support ∈ K ∧ P (h tx).weights.support := by
      obtain ⟨hF, hP⟩ := hUnion tx.2
      have hs := simplexSegment_support_subset tx.1 tx.2.val.val (fold tx.2)
      have hn := (h tx).support_weights_nonempty
      exact ⟨(K.isRelLowerSet_faces hF).2 hs hn, hlower hF hP hs hn⟩
    let H : Homotopy (ContinuousMap.id X) (g.comp f) :=
      { toFun := fun tx => ⟨⟨h tx, (hface tx).1⟩, (hface tx).2⟩
        continuous_toFun := (h.continuous.subtype_mk _).subtype_mk _
        map_zero_left := fun x => Subtype.ext (Subtype.ext (h.map_zero_left x))
        map_one_left := fun x => Subtype.ext (Subtype.ext (h.map_one_left x)) }
    exact ⟨H.symm⟩
  · have h : f.comp g = ContinuousMap.id Y := by
      apply ContinuousMap.ext
      intro y
      exact Subtype.ext (Subtype.ext (faceTransfer_eq_self hne c y.val.val y.prop.2))
    rw [h]


/-- A face belongs to the old-vertex star cluster if it can be coned to
an old vertex. -/
def starClusterFace (G : SimpleGraph V) (O : Set V) (S : Finset V) : Prop :=
  ∃ o ∈ O, G.IsClique (insert o S : Finset V)

omit [Fintype V] in
private theorem starClusterFace_mono {G : SimpleGraph V} {O : Set V} {S T : Finset V}
    (h : starClusterFace G O S) (hTS : T ⊆ S) : starClusterFace G O T := by
  obtain ⟨o, ho, hc⟩ := h
  exact ⟨o, ho, hc.subset (Finset.coe_subset.mpr (Finset.insert_subset_insert _ hTS))⟩

private def outsideVertices (O : Set V) (S : Finset V) : Finset V := S.filter fun v => v ∉ O

omit [Fintype V] [DecidableEq V] in
private theorem outsideVertices_subset (O : Set V) {S T : Finset V} (h : S ⊆ T) :
    outsideVertices O S ⊆ outsideVertices O T := Finset.filter_subset_filter _ h

omit [Fintype V] [DecidableEq V] in
private theorem outsideVertices_eq_empty_iff (O : Set V) (S : Finset V) :
    outsideVertices O S = ∅ ↔ (S : Set V) ⊆ O := by
  simp [outsideVertices, Finset.filter_eq_empty_iff, Set.subset_def]

private def starClusterAllowed (G : SimpleGraph V) (O : Set V) (A : Finset (Finset V))
    (S : Finset V) : Prop := starClusterFace G O S ∧ outsideVertices O S ∈ insert ∅ A

/-- The star-cluster folding preserves a hereditary face condition if
adding a chosen old cone vertex to a face with an outside vertex preserves that
condition. On the old induced graph, the condition uses the original vertex
labels. -/
theorem starClusterRealizationEquiv_onFaces_of_centerCondition {G : SimpleGraph V} {O : Set V}
    (C : V → Prop) (P : Finset V → Prop)
    (hSub : ∀ ⦃F T⦄, F ∈ cliqueComplex G → P F → T ⊆ F → T.Nonempty → P T)
    (hInsert : ∀ ⦃F : Finset V⦄ ⦃c : V⦄, c ∈ O → C c → P F →
      (∃ v ∈ F, v ∉ O) → insert c F ∈ cliqueComplex G → P (insert c F))
    (hcent : ∀ U : Finset V, U.Nonempty → (∀ v ∈ U, v ∉ O) → starClusterFace G O U →
      ∃ c ∈ O, C c ∧ G.IsClique (insert c U : Finset V) ∧
        ∀ v ∈ O, G.IsClique (insert v U : Finset V) → v = c ∨ G.Adj c v) :
    Nonempty (realizationOnFaces (cliqueComplex G) (fun F => starClusterFace G O F ∧ P F) ≃ₕ
      realizationOnFaces (cliqueComplex (G.induce O)) (fun F => P (F.image Subtype.val))) := by
  classical
  let Good (U : Finset V) : Prop := U.Nonempty ∧ (∀ v ∈ U, v ∉ O) ∧ starClusterFace G O U
  let Lower (A : Finset (Finset V)) : Prop :=
    ∀ U ∈ A, ∀ T ⊆ U, T.Nonempty → T ∈ A
  let K := cliqueComplex G
  let L := cliqueComplex (G.induce O)
  let Allowed (A : Finset (Finset V)) (F : Finset V) := starClusterAllowed G O A F ∧ P F
  have adjust (A : Finset (Finset V)) (hA : ∀ U ∈ A, Good U) (hLower : Lower A) :
      Nonempty (realizationOnFaces K (Allowed A) ≃ₕ
        realizationOnFaces L (fun F => P (F.image Subtype.val))) := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with rfl | hne
      · have he : {x : geometricRealization (cliqueComplex G) |
            starClusterAllowed G O ∅ x.val.weights.support} =
            Set.range (inducedCliqueRealizationInclusion G O) := by
          ext x
          rw [inducedCliqueRealizationInclusion_range_iff]
          change (starClusterFace G O x.val.weights.support ∧
            outsideVertices O x.val.weights.support ∈ insert ∅ (∅ : Finset (Finset V))) ↔ _
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false, outsideVertices_eq_empty_iff,
            and_iff_right_iff_imp]
          intro hsub
          obtain ⟨o, ho⟩ := x.val.support_weights_nonempty
          refine ⟨o, hsub ho, ?_⟩
          rw [Finset.insert_eq_of_mem ho]
          exact x.prop.2
        let e := (inducedCliqueRealizationRangeHomeomorph G O).trans (Homeomorph.setCongr he).symm
        have hsupport (x : geometricRealization L) :
            (e x).val.val.weights.support = x.val.weights.support.image Subtype.val := by
          change (inducedCliqueRealizationInclusion G O x).val.weights.support = _
          unfold inducedCliqueRealizationInclusion
          apply realizationMap_support
        let eP := e.subtype (p := fun x => P (x.val.weights.support.image Subtype.val))
          (q := fun x => P x.val.val.weights.support) (fun x => by rw [hsupport])
        let regroup : {x : realizationOnFaces K (starClusterAllowed G O ∅) //
              P x.val.val.weights.support} ≃ₜ realizationOnFaces K (Allowed ∅) :=
          ⟨⟨fun x => ⟨x.val.val, x.val.prop, x.prop⟩, fun x => ⟨⟨x.val, x.prop.1⟩, x.prop.2⟩,
              fun _ => rfl, fun _ => rfl⟩,
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _,
            (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
        exact ⟨(eP.trans regroup).symm.toHomotopyEquiv⟩
      obtain ⟨U, hU, hmax⟩ := A.exists_max_image Finset.card hne
      obtain ⟨hnU, hOU, hSU⟩ := hA U hU
      let B := A.erase U
      have hB : B ⊂ A := Finset.erase_ssubset hU
      have hLowerB : Lower B := by
        intro W hW T hTW hnT
        obtain ⟨hWU, hWA⟩ := Finset.mem_erase.mp hW
        refine Finset.mem_erase.mpr ⟨?_, hLower W hWA T hTW hnT⟩
        intro he
        have hs : U ⊆ W := he ▸ hTW
        exact hWU (Finset.eq_of_subset_of_card_le hs (hmax W hWA)).symm
      obtain ⟨e⟩ := ih B hB (fun W hW => hA W (Finset.mem_of_mem_erase hW)) hLowerB
      obtain ⟨c, hc, hcC, hcU, hcv⟩ := hcent U hnU hOU hSU
      have hnot : c ∉ U := fun h => hOU c h hc
      have hsubP {S T : Finset V} (_ : S ∈ cliqueComplex G) (hS : starClusterAllowed G O A S)
          (hTS : T ⊆ S) (_ : T.Nonempty) : starClusterAllowed G O A T := by
        refine ⟨starClusterFace_mono hS.1 hTS, ?_⟩
        have houts := outsideVertices_subset O hTS
        by_cases ht : (outsideVertices O T).Nonempty
        · apply Finset.mem_insert_of_mem
          rcases Finset.mem_insert.mp hS.2 with he | hm
          · exact (ht.ne_empty (Finset.subset_empty.mp (he ▸ houts))).elim
          · exact hLower _ hm _ houts ht
        · exact Finset.mem_insert.mpr (.inl (Finset.not_nonempty_iff_eq_empty.mp ht))
      have hcone {S : Finset V} (hS : S ∈ cliqueComplex G) (hP : starClusterAllowed G O A S)
          (hs : U ⊆ S) : insert c S ∈ cliqueComplex G ∧ starClusterAllowed G O A (insert c S) := by
        have houts : U ⊆ outsideVertices O S := fun v hv => Finset.mem_filter.mpr ⟨hs hv, hOU v hv⟩
        have hO : outsideVertices O S ∈ A := (Finset.mem_insert.mp hP.2).resolve_left
          (fun he => hnU.ne_empty (Finset.subset_empty.mp (he ▸ houts)))
        have hout : outsideVertices O S = U := (Finset.eq_of_subset_of_card_le houts (hmax _ hO)).symm
        have hcl : G.IsClique (insert c S : Finset V) := by
          rw [Finset.coe_insert, G.isClique_insert]
          refine ⟨hS.2, ?_⟩
          intro v hv hvc'
          have hvc : v ≠ c := hvc'.symm
          by_cases hvout : v ∈ U
          · exact hcU (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvout) hvc'
          · have hvold : v ∈ O := by
              by_contra hn
              exact hvout (hout ▸ Finset.mem_filter.mpr ⟨hv, hn⟩)
            have hclv : G.IsClique (insert v U : Finset V) :=
              hS.2.subset (Finset.coe_subset.mpr (Finset.insert_subset hv hs))
            exact (hcv v hvold hclv).resolve_left hvc
        have he : outsideVertices O (insert c S) = outsideVertices O S := by
          ext v
          by_cases hv : v = c
          · subst v
            simp [outsideVertices, hc]
          · simp [outsideVertices, hv]
        exact ⟨⟨Finset.insert_nonempty _ _, hcl⟩,
          ⟨⟨c, hc, by simpa only [Finset.insert_idem] using hcl⟩, he.symm ▸ hP.2⟩⟩
      let eRemove := realizationFaceRemovalEquiv K (Allowed A)
        (fun {_ _} hf hp ht htn => ⟨hsubP hf hp.1 ht htn, hSub hf hp.2 ht htn⟩) hnU hnot
        (fun {_} hf hp hu => by
          obtain ⟨hface, hallowed⟩ := hcone hf hp.1 hu
          obtain ⟨v, hv⟩ := hnU
          exact ⟨hface, hallowed, hInsert hc hcC hp.2 ⟨v, hu hv, hOU v hv⟩ hface⟩)
      have hEq : {x : geometricRealization K |
          Allowed A x.val.weights.support ∧ ¬ U ⊆ x.val.weights.support} =
          {x : geometricRealization K | Allowed B x.val.weights.support} := by
        ext x
        let S := x.val.weights.support
        change (starClusterAllowed G O A S ∧ P S) ∧ ¬ U ⊆ S ↔
          starClusterAllowed G O B S ∧ P S
        rw [and_right_comm]
        refine and_congr_left' ?_
        have hu : U ⊆ S ↔ U ⊆ outsideVertices O S :=
          ⟨fun h v hv => Finset.mem_filter.mpr ⟨h hv, hOU v hv⟩, fun h => h.trans (Finset.filter_subset _ _)⟩
        constructor
        · rintro ⟨⟨hs, hm⟩, h⟩
          refine ⟨hs, Finset.mem_insert.mpr ((Finset.mem_insert.mp hm).imp_right ?_)⟩
          intro hp
          exact Finset.mem_erase.mpr ⟨fun he => h (hu.mpr he.ge), hp⟩
        · rintro ⟨hs, hm⟩
          rcases Finset.mem_insert.mp hm with he | hm'
          · exact ⟨⟨hs, Finset.mem_insert.mpr (Or.inl he)⟩,
              fun h => hnU.ne_empty (Finset.subset_empty.mp (he ▸ hu.mp h))⟩
          · obtain ⟨hn, ha⟩ := Finset.mem_erase.mp hm'
            exact ⟨⟨hs, Finset.mem_insert_of_mem ha⟩,
              fun h => hn (Finset.eq_of_subset_of_card_le (hu.mp h) (hmax _ ha)).symm⟩
      exact ⟨eRemove.trans ((Homeomorph.setCongr hEq).toHomotopyEquiv.trans e)⟩
  let A := (Finset.univ : Finset (Finset V)).filter Good
  have hGood (U : Finset V) : U ∈ A ↔ Good U := by simp [A]
  have hLower : Lower A := by
    intro U hU T hTU hnT
    obtain ⟨_, hO, hS⟩ := (hGood U).mp hU
    exact (hGood T).mpr ⟨hnT, fun v hv => hO v (hTU hv), starClusterFace_mono hS hTU⟩
  have hEq : {x : geometricRealization K | starClusterFace G O x.val.weights.support ∧ P x.val.weights.support} =
      {x : geometricRealization K | Allowed A x.val.weights.support} := by
    ext x
    change starClusterFace G O x.val.weights.support ∧ P x.val.weights.support ↔
      starClusterAllowed G O A x.val.weights.support ∧ P x.val.weights.support
    refine and_congr_left' ⟨fun h => ⟨h, ?_⟩, And.left⟩
    rcases (outsideVertices O x.val.weights.support).eq_empty_or_nonempty with he | hn
    · exact Finset.mem_insert.mpr (.inl he)
    · apply Finset.mem_insert_of_mem
      exact (hGood _).mpr ⟨hn, fun _ hv => (Finset.mem_filter.mp hv).2,
        starClusterFace_mono h (Finset.filter_subset _ _)⟩
  obtain ⟨e⟩ := adjust A (fun U hU => (hGood U).mp hU) hLower
  exact ⟨(Homeomorph.setCongr hEq).toHomotopyEquiv.trans e⟩


/-- The star-cluster folding for a face condition preserved by all old cone vertices. -/
theorem starClusterRealizationEquiv_onFaces {G : SimpleGraph V} {O : Set V}
    (P : Finset V → Prop)
    (hSub : ∀ ⦃F T⦄, F ∈ cliqueComplex G → P F → T ⊆ F → T.Nonempty → P T)
    (hInsert : ∀ ⦃F : Finset V⦄ ⦃c : V⦄, c ∈ O → P F →
      (∃ v ∈ F, v ∉ O) → insert c F ∈ cliqueComplex G → P (insert c F))
    (hcent : ∀ U : Finset V, U.Nonempty → (∀ v ∈ U, v ∉ O) → starClusterFace G O U →
      ∃ c ∈ O, G.IsClique (insert c U : Finset V) ∧
        ∀ v ∈ O, G.IsClique (insert v U : Finset V) → v = c ∨ G.Adj c v) :
    Nonempty (realizationOnFaces (cliqueComplex G) (fun F => starClusterFace G O F ∧ P F) ≃ₕ
      realizationOnFaces (cliqueComplex (G.induce O)) (fun F => P (F.image Subtype.val))) :=
  starClusterRealizationEquiv_onFaces_of_centerCondition (fun _ => True) P hSub
    (fun {_ _} hc _ => hInsert hc) (fun U hn ho hs => by
      obtain ⟨c, hc, hu, ha⟩ := hcent U hn ho hs
      exact ⟨c, hc, trivial, hu, ha⟩)

/-- A cone center in the old common neighborhood of every outside face in
the star cluster yields a homotopy equivalence of the cluster with the old
induced realization. -/
theorem starClusterRealizationEquiv {G : SimpleGraph V} {O : Set V}
    (hcent : ∀ U : Finset V, U.Nonempty → (∀ v ∈ U, v ∉ O) → starClusterFace G O U →
      ∃ c ∈ O, G.IsClique (insert c U : Finset V) ∧
        ∀ v ∈ O, G.IsClique (insert v U : Finset V) → v = c ∨ G.Adj c v) :
    Nonempty (realizationOnFaces (cliqueComplex G) (starClusterFace G O) ≃ₕ
      geometricRealization (cliqueComplex (G.induce O))) := by
  obtain ⟨e⟩ := starClusterRealizationEquiv_onFaces (fun _ => True)
    (fun {_ _} _ _ _ _ => trivial) (fun {_ _} _ _ _ _ => trivial) hcent
  let src : realizationOnFaces (cliqueComplex G) (starClusterFace G O) ≃ₜ
      realizationOnFaces (cliqueComplex G) (fun F => starClusterFace G O F ∧ True) :=
    ⟨⟨fun x => ⟨x.val, x.prop, trivial⟩, fun x => ⟨x.val, x.prop.1⟩, fun _ => rfl, fun _ => rfl⟩,
      continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  let tgt : realizationOnFaces (cliqueComplex (G.induce O)) (fun _ => True) ≃ₜ
      geometricRealization (cliqueComplex (G.induce O)) :=
    ⟨⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩,
      continuous_subtype_val, continuous_id.subtype_mk _⟩
  exact ⟨src.toHomotopyEquiv.trans (e.trans tgt.toHomotopyEquiv)⟩

/-- The deletion of a finite family of faces is a homotopy equivalence when
each face can be coned without reintroducing any of the other removed faces. -/
theorem realizationFaceFamilyRemovalEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hP : ∀ ⦃F T⦄, F ∈ K → P F → T ⊆ F → T.Nonempty → P T)
    (R : Finset (Finset V)) (hn : ∀ U ∈ R, U.Nonempty)
    (hcenter : ∀ U ∈ R, ∃ c ∉ U, ∀ F ∈ K, P F → U ⊆ F →
      insert c F ∈ K ∧ P (insert c F) ∧ ∀ W ∈ R, W ⊆ insert c F → W ⊆ F) :
    Nonempty (realizationOnFaces K P ≃ₕ realizationOnFaces K (fun F =>
      P F ∧ ∀ U ∈ R, ¬ U ⊆ F)) := by
  induction R using Finset.induction_on with
  | empty =>
    have he : {x : geometricRealization K | P x.val.weights.support} =
        {x : geometricRealization K | P x.val.weights.support ∧
          ∀ U ∈ (∅ : Finset (Finset V)), ¬ U ⊆ x.val.weights.support} := by
      ext x
      simp
    exact ⟨(Homeomorph.setCongr he).toHomotopyEquiv⟩
  | @insert U R hu ih =>
    obtain ⟨e⟩ := ih (fun W hW => hn W (Finset.mem_insert_of_mem hW)) (fun W hW => by
      obtain ⟨c, hc, h⟩ := hcenter W (Finset.mem_insert_of_mem hW)
      exact ⟨c, hc, fun F hF hp hw => ⟨(h F hF hp hw).1, (h F hF hp hw).2.1,
        fun T hT => (h F hF hp hw).2.2 T (Finset.mem_insert_of_mem hT)⟩⟩)
    let P' (F : Finset V) := P F ∧ ∀ W ∈ R, ¬ W ⊆ F
    obtain ⟨c, hc, h⟩ := hcenter U (Finset.mem_insert_self _ _)
    have hP' {F T : Finset V} (hF : F ∈ K) (hp : P' F) (ht : T ⊆ F) (hne : T.Nonempty) : P' T :=
      ⟨hP hF hp.1 ht hne, fun W hW hw => hp.2 W hW (hw.trans ht)⟩
    have hcone {F : Finset V} (hF : F ∈ K) (hp : P' F) (huF : U ⊆ F) :
        insert c F ∈ K ∧ P' (insert c F) := by
      obtain ⟨ha, hb, hw⟩ := h F hF hp.1 huF
      exact ⟨ha, hb, fun W hW hs => hp.2 W hW (hw W (Finset.mem_insert_of_mem hW) hs)⟩
    let f := realizationFaceRemovalEquiv K P' (fun {_ _} hf hp ht htn => hP' hf hp ht htn)
      (hn U (Finset.mem_insert_self _ _)) hc (fun {_} hf hp hs => hcone hf hp hs)
    have hEq : {x : geometricRealization K | P' x.val.weights.support ∧ ¬ U ⊆ x.val.weights.support} =
        {x : geometricRealization K | P x.val.weights.support ∧
          ∀ W ∈ insert U R, ¬ W ⊆ x.val.weights.support} := by
      ext x
      simp only [Set.mem_ofPred_eq, P', Finset.mem_insert, forall_eq_or_imp]
      tauto
    exact ⟨e.trans (f.trans (Homeomorph.setCongr hEq).toHomotopyEquiv)⟩

/-- Two points in the same allowed simplex are joined by their barycentric
line segment. -/
theorem realizationOnFaces_joined_of_support_union {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (P : Finset V → Prop)
    (hlower : ∀ ⦃F T⦄, P F → T ⊆ F → P T)
    {x y : realizationOnFaces K P}
    (hK : x.val.val.weights.support ∪ y.val.val.weights.support ∈ K)
    (hP : P (x.val.val.weights.support ∪ y.val.val.weights.support)) : Joined x y := by
  let H := simplexSegmentHomotopy (ContinuousMap.const Unit x.val.val) (ContinuousMap.const Unit y.val.val)
  let f : C(unitInterval, StdSimplex ℝ V) :=
    H.toContinuousMap.comp ⟨fun t => (t, ()), continuous_id.prodMk continuous_const⟩
  have hsub (t : unitInterval) : (f t).weights.support ⊆
      x.val.val.weights.support ∪ y.val.val.weights.support := simplexSegment_support_subset _ _ _
  let F (t : unitInterval) : realizationOnFaces K P :=
    ⟨⟨f t, (K.isRelLowerSet_faces hK).2 (hsub t) (f t).support_weights_nonempty⟩, hlower hP (hsub t)⟩
  have hF : Continuous F := (f.continuous.subtype_mk _).subtype_mk _
  exact ⟨⟨⟨F, hF⟩, Subtype.ext (Subtype.ext (H.map_zero_left ())),
    Subtype.ext (Subtype.ext (H.map_one_left ()))⟩⟩


end
end DaisyRips
