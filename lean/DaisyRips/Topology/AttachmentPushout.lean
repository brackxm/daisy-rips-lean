/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.AttachmentTopology
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Homeomorph.Lemmas

open Finset Set SimpleGraph Convexity ContinuousMap Topology

namespace DaisyRips

/-- A simplex supported on the range of an injection lifts to its source.
This also handles an empty source, since then no such simplex can exist. -/
theorem simplexMap_exists_of_support_subset_range
    {V W : Type*} (f : V → W) (hf : Function.Injective f)
    (x : StdSimplex ℝ W) (hx : (x.weights.support : Set W) ⊆ Set.range f) :
    ∃ y : StdSimplex ℝ V, StdSimplex.map f y = x := by
  classical
  let w := Finsupp.comapDomain f x.weights hf.injOn
  have hw : Finsupp.mapDomain f w = x.weights :=
    Finsupp.mapDomain_comapDomain f hf x.weights hx
  have htotal : w.sum (fun _ r => r) = 1 := by
    have ht := x.total
    rw [← hw, Finsupp.sum_mapDomain_index] at ht
    · exact ht
    · simp
    · simp
  let y : StdSimplex ℝ V :=
    ⟨w, fun v => by simp [w, Finsupp.comapDomain_apply], htotal⟩
  exact ⟨y, StdSimplex.ext hw⟩

/-- Exact range of a realization map that both preserves and reflects faces. -/
theorem realizationMap_range_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    (f : V → W) (hf : Function.Injective f)
    (hfaces : ∀ s : Finset V, s.image f ∈ L ↔ s ∈ K)
    (x : geometricRealization L) :
    x ∈ Set.range (realizationMap f (fun s hs => (hfaces s).2 hs)) ↔
      (x.1.weights.support : Set W) ⊆ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    change ((StdSimplex.map f y.1).weights.support : Set W) ⊆ Set.range f
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg y.1.nonneg]
    simpa only [Finset.coe_image] using
      (Set.image_subset_range f (y.1.weights.support : Set V))
  · intro hx
    obtain ⟨y, hy⟩ := simplexMap_exists_of_support_subset_range f hf x.1 hx
    have hsupp : y.weights.support.image f = x.1.weights.support := by
      rw [← hy, StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg y.nonneg]
    have hyface : y.weights.support ∈ K := (hfaces _).1 (by rw [hsupp]; exact x.2)
    exact ⟨⟨y, hyface⟩, Subtype.ext hy⟩

/-- Membership in a graph realization is a closed coordinate condition. -/
theorem cliqueRealization_membership_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : StdSimplex ℝ V) :
    x.weights.support ∈ cliqueComplex G ↔
      ∀ v w, v ≠ w → ¬ G.Adj v w → x.weights v = 0 ∨ x.weights w = 0 := by
  constructor
  · intro hx v w hvw hbad
    by_contra h
    push Not at h
    exact hbad (hx.2 (Finsupp.mem_support_iff.mpr h.1)
      (Finsupp.mem_support_iff.mpr h.2) hvw)
  · intro hx
    refine ⟨x.support_weights_nonempty, ?_⟩
    intro v hv w hw hvw
    by_contra hbad
    rcases hx v w hvw hbad with h | h
    · exact (Finsupp.mem_support_iff.mp hv) h
    · exact (Finsupp.mem_support_iff.mp hw) h

theorem isClosed_cliqueRealization {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsClosed {x : StdSimplex ℝ V | x.weights.support ∈ cliqueComplex G} := by
  simp only [cliqueRealization_membership_iff, Set.ofPred_forall]
  exact isClosed_iInter (fun v => isClosed_iInter (fun w =>
    isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      (isClosed_eq (StdSimplex.continuous_weights_apply ℝ v) continuous_const).union
        (isClosed_eq (StdSimplex.continuous_weights_apply ℝ w) continuous_const)))))

instance cliqueRealization_compactSpace {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) : CompactSpace (geometricRealization (cliqueComplex G)) :=
  isCompact_iff_compactSpace.mp (isClosed_cliqueRealization G).isCompact

instance finiteSimplex_t2Space {V : Type*} [Finite V] : T2Space (StdSimplex ℝ V) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).t2Space

/-- A vertex injection preserving and reflecting adjacency preserves and reflects flag faces. -/
theorem cliqueComplex_image_face_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ v w, H.Adj (f v) (f w) ↔ G.Adj v w) (s : Finset V) :
    s.image f ∈ cliqueComplex H ↔ s ∈ cliqueComplex G := by
  simp only [mem_cliqueComplex_iff, Finset.image_nonempty, Finset.coe_image]
  constructor
  · rintro ⟨hne, hc⟩
    exact ⟨hne, fun v hv w hw hvw =>
      (hadj v w).1 (hc ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ (hf.ne hvw))⟩
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_⟩
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    exact (hadj v w).2 (hc hv hw (fun e => hvw (congrArg f e)))

/-- The concrete simplicial cone on the neighborhood, with an apex even for empty N. -/
abbrev attachmentCone {V : Type*} [DecidableEq V] (G : SimpleGraph V) (N : Set V) :=
  geometricRealization (cliqueComplex (attachVertexGraph (G.induce N) Set.univ))

/-- The vertex injection of the neighborhood cone into the attachment. -/
def attachmentConeVertexMap {V : Type*} (N : Set V) : Option N → Option V :=
  Option.map Subtype.val

theorem attachmentConeVertexMap_injective {V : Type*} (N : Set V) :
    Function.Injective (attachmentConeVertexMap N) :=
  Option.map_injective Subtype.val_injective

theorem attachmentConeVertexMap_adj_iff {V : Type*}
    (G : SimpleGraph V) (N : Set V) (v w : Option N) :
    (attachVertexGraph G N).Adj (attachmentConeVertexMap N v) (attachmentConeVertexMap N w) ↔
      (attachVertexGraph (G.induce N) Set.univ).Adj v w := by
  cases v <;> cases w <;> simp [attachmentConeVertexMap, attachVertexGraph]

theorem attachmentCone_image_face_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) (s : Finset (Option N)) :
    s.image (attachmentConeVertexMap N) ∈ cliqueComplex (attachVertexGraph G N) ↔
      s ∈ cliqueComplex (attachVertexGraph (G.induce N) Set.univ) :=
  cliqueComplex_image_face_iff _ _ _ (attachmentConeVertexMap_injective N)
    (attachmentConeVertexMap_adj_iff G N) s

noncomputable def attachmentConeInclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    C(attachmentCone G N, geometricRealization (cliqueComplex (attachVertexGraph G N))) :=
  realizationMap (attachmentConeVertexMap N)
    (fun s hs => (attachmentCone_image_face_iff G N s).2 hs)

theorem isEmbedding_attachmentConeInclusion {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) : Topology.IsEmbedding (attachmentConeInclusion G N) :=
  isEmbedding_realizationMap _ (attachmentConeVertexMap_injective N) _

/-- Old-stage points are exactly the attached points of zero apex weight. -/
theorem attachOldRealizationInclusion_range {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueComplex (attachVertexGraph G N))) :
    x ∈ Set.range (attachOldRealizationInclusion G N) ↔ x.1.weights none = 0 := by
  rw [show x ∈ Set.range (attachOldRealizationInclusion G N) ↔
    (x.1.weights.support : Set (Option V)) ⊆ Set.range Option.some from
    realizationMap_range_iff Option.some (Option.some_injective V)
      (attachVertexGraph_old_face_iff G N) x]
  constructor
  · intro h
    by_contra hn
    obtain ⟨v, hv⟩ := h (Finsupp.mem_support_iff.mpr hn)
    cases hv
  · intro h v hv
    cases v with
    | none => exact False.elim ((Finsupp.mem_support_iff.mp hv) h)
    | some v => exact ⟨v, rfl⟩

/-- Cone-stratum points are exactly those with no weight outside N. -/
theorem attachmentConeInclusion_range {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueComplex (attachVertexGraph G N))) :
    x ∈ Set.range (attachmentConeInclusion G N) ↔
      ∀ v, v ∉ N → x.1.weights (some v) = 0 := by
  rw [show x ∈ Set.range (attachmentConeInclusion G N) ↔
    (x.1.weights.support : Set (Option V)) ⊆ Set.range (attachmentConeVertexMap N) from
    realizationMap_range_iff _ (attachmentConeVertexMap_injective N)
      (attachmentCone_image_face_iff G N) x]
  constructor
  · intro h v hv
    by_contra hw
    obtain ⟨w, he⟩ := h (Finsupp.mem_support_iff.mpr hw)
    cases w with
    | none => cases he
    | some w => exact hv ((Option.some.inj he) ▸ w.2)
  · intro h v hv
    cases v with
    | none => exact ⟨none, rfl⟩
    | some v =>
      have hn : v ∈ N := by
        by_contra hn
        exact (Finsupp.mem_support_iff.mp hv) (h v hn)
      exact ⟨some ⟨v, hn⟩, rfl⟩

/-- Every attached point belongs to the old stratum or the neighborhood cone. -/
theorem attachment_realization_cover {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueComplex (attachVertexGraph G N))) :
    x ∈ Set.range (attachOldRealizationInclusion G N) ∨
      x ∈ Set.range (attachmentConeInclusion G N) := by
  classical
  by_cases hn : x.1.weights none = 0
  · exact Or.inl ((attachOldRealizationInclusion_range G N x).2 hn)
  · apply Or.inr
    rw [attachmentConeInclusion_range]
    intro v hv
    by_contra hw
    have hf := (attachVertexGraph_face_iff G N x.1.weights.support).1 x.2
    exact hv (hf.2.2 (Finsupp.mem_support_iff.mpr hn) v (Finsupp.mem_support_iff.mpr hw))

/-- The two realized boundary inclusions agree in the attachment. -/
theorem attachmentCone_square {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :
    (attachmentConeInclusion G N).comp (attachOldRealizationInclusion (G.induce N) Set.univ) =
      (attachOldRealizationInclusion G N).comp (inducedCliqueRealizationInclusion G N) := by
  ext x : 1
  apply Subtype.ext
  change StdSimplex.map (attachmentConeVertexMap N) (StdSimplex.map Option.some x.1) =
    StdSimplex.map Option.some (StdSimplex.map (fun v : N => v.1) x.1)
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
  rfl

/-- The intersection of the old and cone strata is exactly the actual
neighborhood realization, with both boundary maps identified. -/
theorem attachment_realization_overlap {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueComplex G)) (c : attachmentCone G N)
    (h : attachOldRealizationInclusion G N x = attachmentConeInclusion G N c) :
    ∃ a : geometricRealization (cliqueComplex (G.induce N)),
      inducedCliqueRealizationInclusion G N a = x ∧
        attachOldRealizationInclusion (G.induce N) Set.univ a = c := by
  classical
  have hz := (attachmentConeInclusion_range G N (attachOldRealizationInclusion G N x)).1
    ⟨c, h.symm⟩
  have hfaces := cliqueComplex_image_face_iff (G.induce N) G
    (fun v : N => v.1) Subtype.val_injective (fun _ _ => Iff.rfl)
  have hr := realizationMap_range_iff (K := cliqueComplex (G.induce N))
    (L := cliqueComplex G) (fun v : N => v.1) Subtype.val_injective hfaces x
  have hx : x ∈ Set.range (inducedCliqueRealizationInclusion G N) := by
    apply hr.2
    intro v hv
    by_cases hn : v ∈ N
    · exact ⟨⟨v, hn⟩, rfl⟩
    · have hval : (attachOldRealizationInclusion G N x).1.weights (some v) = x.1.weights v :=
        Finsupp.mapDomain_apply_of_injective (Option.some_injective V) x.1.weights v
      exact False.elim ((Finsupp.mem_support_iff.mp hv) (hval.symm.trans (hz v hn)))
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, ha, ?_⟩
  apply (isEmbedding_attachmentConeInclusion G N).injective
  have hc := congrArg (fun f => f a) (attachmentCone_square G N)
  exact hc.trans ((congrArg (attachOldRealizationInclusion G N) ha).trans h)

/-- Explicit gluing generators: only equal boundary points are identified.
`Quot` takes their equivalence closure; no kernel relation is used. -/
inductive AttachmentGlue {A X C : Type*} (i : A → X) (j : A → C) :
    X ⊕ C → X ⊕ C → Prop
  | glue (a : A) : AttachmentGlue i j (Sum.inl (i a)) (Sum.inr (j a))

/-- The topological attachment of `C` to `X` along their specified boundary.
The cone includes its apex independently of whether the boundary is empty. -/
abbrev AttachmentPushout {A X C : Type*} (i : A → X) (j : A → C) :=
  Quot (AttachmentGlue i j)

/-- Canonical inclusion of the old piece in the gluing quotient. -/
noncomputable def attachmentPushoutInl
    {A X C : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace C]
    (i : C(A, X)) (j : C(A, C)) : C(X, AttachmentPushout i j) :=
  ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- Canonical inclusion of the cone piece in the gluing quotient. -/
noncomputable def attachmentPushoutInr
    {A X C : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace C]
    (i : C(A, X)) (j : C(A, C)) : C(C, AttachmentPushout i j) :=
  ⟨fun c => Quot.mk _ (Sum.inr c), continuous_quot_mk.comp continuous_inr⟩

theorem attachmentPushout_boundary_commutes
    {A X C : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace C]
    (i : C(A, X)) (j : C(A, C)) :
    (attachmentPushoutInl i j).comp i = (attachmentPushoutInr i j).comp j := by
  ext a
  exact Quot.sound (AttachmentGlue.glue a)

/-- Maps out of the quotient are determined by their restrictions to its two pieces. -/
theorem attachmentPushout_hom_ext
    {A X C Z : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace C] [TopologicalSpace Z]
    (i : C(A, X)) (j : C(A, C)) (f g : C(AttachmentPushout i j, Z))
    (hleft : f.comp (attachmentPushoutInl i j) = g.comp (attachmentPushoutInl i j))
    (hright : f.comp (attachmentPushoutInr i j) = g.comp (attachmentPushoutInr i j)) : f = g := by
  ext q
  refine Quot.inductionOn q ?_
  intro p
  cases p with
  | inl x => exact congrArg (fun h => h x) hleft
  | inr c => exact congrArg (fun h => h c) hright

/-- An empty boundary imposes no identifications: the apex-containing cone
remains a separate summand rather than disappearing. -/
noncomputable def attachmentPushoutEmptyBoundaryHomeomorph
    {A X C : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace C]
    [IsEmpty A] (i : C(A, X)) (j : C(A, C)) : AttachmentPushout i j ≃ₜ X ⊕ C where
  toFun := Quot.lift id (by
    intro p q h
    cases h with
    | glue a => exact isEmptyElim a)
  invFun := Quot.mk _
  left_inv q := Quot.inductionOn q (fun _ => rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

/-- Continuous maps agreeing on the boundary descend through the explicit gluing quotient. -/
noncomputable def attachmentPushoutMap
    {A X C Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace C] [TopologicalSpace Y]
    (i : C(A, X)) (j : C(A, C)) (u : C(X, Y)) (v : C(C, Y))
    (h : u.comp i = v.comp j) : C(AttachmentPushout i j, Y) where
  toFun := Quot.lift (Sum.elim u v) (by
    intro p q hpq
    cases hpq with
    | glue a => exact congrArg (fun f => f a) h)
  continuous_toFun := continuous_quot_lift _ (u.continuous.sumElim v.continuous)

/-- The continuous universal property of the explicitly generated topological pushout. -/
theorem attachmentPushout_existsUnique
    {A X C Z : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace C] [TopologicalSpace Z]
    (i : C(A, X)) (j : C(A, C)) (u : C(X, Z)) (v : C(C, Z))
    (h : u.comp i = v.comp j) :
    ∃! f : C(AttachmentPushout i j, Z),
      f.comp (attachmentPushoutInl i j) = u ∧ f.comp (attachmentPushoutInr i j) = v := by
  refine ⟨attachmentPushoutMap i j u v h, ⟨rfl, rfl⟩, ?_⟩
  intro f hf
  exact attachmentPushout_hom_ext i j f (attachmentPushoutMap i j u v h) hf.1 hf.2

/-- Exact cover and overlap identify the gluing quotient with its target. -/
theorem attachmentPushoutMap_bijective
    {A X C Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace C] [TopologicalSpace Y]
    (i : C(A, X)) (j : C(A, C)) (u : C(X, Y)) (v : C(C, Y))
    (h : u.comp i = v.comp j)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hcover : ∀ y, y ∈ Set.range u ∨ y ∈ Set.range v)
    (hoverlap : ∀ x c, u x = v c → ∃ a, i a = x ∧ j a = c) :
    Function.Bijective (attachmentPushoutMap i j u v h) := by
  constructor
  · intro p q
    refine Quot.inductionOn p ?_
    intro p
    refine Quot.inductionOn q ?_
    intro q he
    cases p with
    | inl x =>
      cases q with
      | inl y => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (hu he)
      | inr c =>
        obtain ⟨a, ha, hb⟩ := hoverlap x c he
        rw [← ha, ← hb]
        exact Quot.sound (AttachmentGlue.glue a)
    | inr c =>
      cases q with
      | inl x =>
        obtain ⟨a, ha, hb⟩ := hoverlap x c he.symm
        rw [← ha, ← hb]
        exact (Quot.sound (AttachmentGlue.glue a)).symm
      | inr d => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (hv he)
  · intro y
    rcases hcover y with ⟨x, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨Quot.mk _ (Sum.inl x), rfl⟩
    · exact ⟨Quot.mk _ (Sum.inr c), rfl⟩

/-- For compact pieces and a Hausdorff target, the comparison is a homeomorphism. -/
noncomputable def attachmentPushoutHomeomorph
    {A X C Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace C] [TopologicalSpace Y] [CompactSpace X] [CompactSpace C] [T2Space Y]
    (i : C(A, X)) (j : C(A, C)) (u : C(X, Y)) (v : C(C, Y))
    (h : u.comp i = v.comp j)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hcover : ∀ y, y ∈ Set.range u ∨ y ∈ Set.range v)
    (hoverlap : ∀ x c, u x = v c → ∃ a, i a = x ∧ j a = c) :
    AttachmentPushout i j ≃ₜ Y :=
  (Equiv.ofBijective (attachmentPushoutMap i j u v h)
    (attachmentPushoutMap_bijective i j u v h hu hv hcover hoverlap)).toHomeomorphOfContinuousClosed
      (attachmentPushoutMap i j u v h).continuous
      (attachmentPushoutMap i j u v h).continuous.isClosedMap

/-- The explicit realized gluing model of the graph attachment. -/
abbrev graphAttachmentPushout {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : Set V) :=
  AttachmentPushout (inducedCliqueRealizationInclusion G N)
    (attachOldRealizationInclusion (G.induce N) Set.univ)

/-- The actual finite graph attachment is homeomorphic to the quotient of its
old realization and concrete neighborhood cone glued along the actual boundary. -/
noncomputable def graphAttachmentPushoutHomeomorph
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V) :
    graphAttachmentPushout G N ≃ₜ geometricRealization (cliqueComplex (attachVertexGraph G N)) :=
  attachmentPushoutHomeomorph (inducedCliqueRealizationInclusion G N)
    (attachOldRealizationInclusion (G.induce N) Set.univ)
    (attachOldRealizationInclusion G N) (attachmentConeInclusion G N)
    (attachmentCone_square G N).symm
    (isEmbedding_attachOldRealizationInclusion G N).injective
    (isEmbedding_attachmentConeInclusion G N).injective
    (attachment_realization_cover G N) (attachment_realization_overlap G N)

/-- The homeomorphism realizes the actual old-stage inclusion. -/
theorem graphAttachmentPushoutHomeomorph_inl
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (x : geometricRealization (cliqueComplex G)) :
    graphAttachmentPushoutHomeomorph G N
      (attachmentPushoutInl (inducedCliqueRealizationInclusion G N)
        (attachOldRealizationInclusion (G.induce N) Set.univ) x) =
      attachOldRealizationInclusion G N x := rfl

/-- The homeomorphism realizes the actual cone-stratum inclusion. -/
theorem graphAttachmentPushoutHomeomorph_inr
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (N : Set V)
    (c : attachmentCone G N) :
    graphAttachmentPushoutHomeomorph G N
      (attachmentPushoutInr (inducedCliqueRealizationInclusion G N)
        (attachOldRealizationInclusion (G.induce N) Set.univ) c) =
      attachmentConeInclusion G N c := rfl

/-- In the empty-neighborhood case the attachment is the disjoint union of
the old realization and the (apex-containing) cone on the empty neighborhood. -/
noncomputable def graphAttachmentEmptyNeighborhoodHomeomorph
    {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    geometricRealization (cliqueComplex (attachVertexGraph G (∅ : Set V))) ≃ₜ
      geometricRealization (cliqueComplex G) ⊕ attachmentCone G (∅ : Set V) := by
  letI := attachEmptyNeighborhood_isEmpty G
  exact (graphAttachmentPushoutHomeomorph G (∅ : Set V)).symm.trans
    (attachmentPushoutEmptyBoundaryHomeomorph _ _)

end DaisyRips
