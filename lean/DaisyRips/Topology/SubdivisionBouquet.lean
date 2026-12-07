/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.DiscreteClique
import DaisyRips.Topology.ClosedCoverMaps
import DaisyRips.Topology.AttachmentModels
import DaisyRips.Topology.GraphSubdivision
import DaisyRips.Combinatorics.GraphDeletion
import DaisyRips.Topology.SubdivisionStar

open ContinuousMap Convexity Set SimpleGraph

namespace DaisyRips

/-- A finite discrete family of actual paths gives a joint nullhomotopy.
Closed singleton fibers make the continuity argument independent of any HEP. -/
noncomputable def finiteDiscreteNullHomotopyToPoint {A X : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace X] [PathConnectedSpace X]
    (f : C(A,X)) (q : X) : Homotopy f (ContinuousMap.const A q) := by
  classical
  let P (a : A) : Path (f a) q := PathConnectedSpace.somePath (f a) q
  let S : A → Set (unitInterval × A) := fun a => {z | z.2=a}
  let F (a : A) : C(S a,X) :=
    ⟨fun z => P a z.1.1, (P a).continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
  have hagree : ∀ a b z (ha : z∈S a) (hb : z∈S b), F a ⟨z,ha⟩=F b ⟨z,hb⟩ := by
    intro a b z ha hb
    have hab : a=b := ha.symm.trans hb
    change P a z.1=P b z.1
    exact congrArg (fun w => P w z.1) hab
  have hcover : ⋃ a,S a=Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact Set.mem_iUnion.mpr ⟨z.2,rfl⟩
  have hclosed : ∀ a,IsClosed (S a) := fun a => isClosed_eq continuous_snd continuous_const
  let D := finiteClosedCoverMap S F hagree hcover hclosed
  refine ⟨D,?_,?_⟩
  · intro a
    have h := finiteClosedCoverMap_coe S F hagree hcover hclosed (i:=a) ⟨(0,a),rfl⟩
    exact h.trans (P a).source
  · intro a
    have h := finiteClosedCoverMap_coe S F hagree hcover hclosed (i:=a) ⟨(1,a),rfl⟩
    exact h.trans (P a).target

/-- Transport a finite-discrete nullhomotopy through an actual domain homeomorphism. -/
noncomputable def nullHomotopyToPointOfDiscreteHomeomorph {A D X : Type*}
    [TopologicalSpace A] [TopologicalSpace D] [DiscreteTopology D] [Finite D]
    [TopologicalSpace X] [PathConnectedSpace X]
    (e : A ≃ₜ D) (f : C(A,X)) (q : X) : Homotopy f (ContinuousMap.const A q) := by
  let f' : C(D,X) := f.comp ⟨e.symm,e.symm.continuous⟩
  let H := finiteDiscreteNullHomotopyToPoint f' q
  let C : C(unitInterval × A,X) := H.toContinuousMap.comp
    ⟨fun z => (z.1,e z.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  refine ⟨C,?_,?_⟩
  · intro a
    exact (H.map_zero_left (e a)).trans (congrArg f (e.symm_apply_apply a))
  · intro a
    exact H.map_one_left (e a)

/-- Any actual two-point space has an actual circle as unreduced suspension. -/
noncomputable def twoPointSuspensionCircleHomeomorph {A : Type*} [TopologicalSpace A]
    (e : A ≃ₜ Bool) : ConeSuspension A ≃ₜ EuclideanSphereModel 1 :=
  (coneSuspensionHomeomorphCongr (e.trans boolZeroSphereHomeomorph)).trans
    (euclideanSphereSuspensionHomeomorph 0)

@[simp] theorem twoPointSuspensionCircleHomeomorph_south {A : Type*} [TopologicalSpace A]
    (e : A ≃ₜ Bool) : twoPointSuspensionCircleHomeomorph e (coneSuspensionSouth A)=
      euclideanSphereBasepoint 1 := by
  change euclideanSphereSuspensionHomeomorph 0
    (coneSuspensionHomeomorphCongr (e.trans boolZeroSphereHomeomorph) (coneSuspensionSouth A))=_
  rw [coneSuspensionHomeomorphCongr_south,euclideanSphereSuspensionHomeomorph_south]

/-- Adding a vertex with an actual two-point edgeless link adds one circle.
The old target is changed before splitting the null cone, so no based
rectification of the old-stage equivalence is assumed. -/
noncomputable def twoPointAttachmentCircleModelEquiv {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (N : Set V) (n : ℕ)
    (eG : geometricRealization (cliqueComplex G) ≃ₕ SphereBouquet 1 n)
    (eN : geometricRealization (cliqueComplex (G.induce N)) ≃ₜ Bool) :
    geometricRealization (cliqueComplex (attachVertexGraph G N)) ≃ₕ SphereBouquet 1 (n+1) := by
  letI := sphereBouquet_pathConnectedSpace 1 (by omega) n
  let f := inducedCliqueRealizationInclusion G N
  let q := sphereBouquetBasepoint 1 n
  let H := nullHomotopyToPointOfDiscreteHomeomorph eN (eG.toFun.comp f) q
  let eS : BasedHomeomorph (coneSuspensionSouth (geometricRealization (cliqueComplex (G.induce N))))
      (euclideanSphereBasepoint 1) :=
    ⟨twoPointSuspensionCircleHomeomorph eN,twoPointSuspensionCircleHomeomorph_south eN⟩
  exact (graphStandardMappingConeHomeomorph G N).symm.toHomotopyEquiv.trans
    ((mappingConeTargetNullHomotopyEquiv f eG q H).trans
      ((basedWedgeCongr (BasedHomeomorph.refl q) eS).toHomeomorph.toHomotopyEquiv))

/-- All original vertices remain; only selected nonstar midpoint slots are added. -/
abbrev SubdivisionStageVertex {V : Type*} (G : SimpleGraph V) (r : V)
    (T : Finset G.edgeSet) := V ⊕ {e : G.edgeSet // r∈e.1 ∨ e∈T}

/-- Incidence graph for the pivot-star midpoint slots and selected further edges. -/
def subdivisionStageGraph {V : Type*} (G : SimpleGraph V) (r : V)
    (T : Finset G.edgeSet) : SimpleGraph (SubdivisionStageVertex G r T) where
  Adj x y := match x,y with
    | .inl v,.inr e => v∈e.1.1
    | .inr e,.inl v => v∈e.1.1
    | _,_ => False
  symm.symm x y h := by cases x <;> cases y <;> exact h
  loopless.irrefl x := by cases x <;> simp

/-- Natural vertex inclusion for nested finite midpoint selections. -/
def subdivisionStageInclusion {V : Type*} (G : SimpleGraph V) (r : V)
    {T U : Finset G.edgeSet} (h : T⊆U) :
    SubdivisionStageVertex G r T → SubdivisionStageVertex G r U
  | .inl v => .inl v
  | .inr e => .inr ⟨e.1,e.2.elim Or.inl (fun he => Or.inr (h he))⟩

theorem subdivisionStageInclusion_injective {V : Type*} (G : SimpleGraph V) (r : V)
    {T U : Finset G.edgeSet} (h : T⊆U) : Function.Injective (subdivisionStageInclusion G r h) := by
  intro x y hxy
  let forget : SubdivisionStageVertex G r U → V⊕G.edgeSet
    | .inl v => .inl v
    | .inr e => .inr e.1
  have hh := congrArg forget hxy
  cases x with
  | inl v =>
    cases y with
    | inl w => exact congrArg Sum.inl (Sum.inl.inj hxy)
    | inr f =>
      change (Sum.inl v : V⊕G.edgeSet)=Sum.inr f.1 at hh
      cases hh
  | inr e =>
    cases y with
    | inl w =>
      change (Sum.inr e.1 : V⊕G.edgeSet)=Sum.inl w at hh
      cases hh
    | inr f =>
      change (Sum.inr e.1 : V⊕G.edgeSet)=Sum.inr f.1 at hh
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hh))

/-- The actual new midpoint, distinct from all old vertices when it is nonstar. -/
def subdivisionStageNewVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet) :
    SubdivisionStageVertex G r (insert e T) :=
  .inr ⟨e,Or.inr (Finset.mem_insert_self e T)⟩

/-- The finite list of midpoint slots not already in the pivot spanning star. -/
noncomputable def subdivisionNonstarEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => r∉e.1)

@[simp] theorem mem_subdivisionNonstarEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) (e : G.edgeSet) :
    e∈subdivisionNonstarEdges G r ↔ r∉e.1 := by
  classical
  simp [subdivisionNonstarEdges]

/-- After all nonstar slots are inserted, the graph is the full actual subdivision. -/
noncomputable def subdivisionStageFullIso {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : V) :
    subdivisionStageGraph G r (subdivisionNonstarEdges G r) ≃g edgeSubdivisionGraph G := by
  classical
  let f : SubdivisionStageVertex G r (subdivisionNonstarEdges G r) → V⊕G.edgeSet
    | .inl v => .inl v
    | .inr e => .inr e.1
  let g : V⊕G.edgeSet → SubdivisionStageVertex G r (subdivisionNonstarEdges G r)
    | .inl v => .inl v
    | .inr e => .inr ⟨e,by
        by_cases he : r∈e.1
        · exact Or.inl he
        · exact Or.inr ((mem_subdivisionNonstarEdges G r e).mpr he)⟩
  refine { toEquiv := ⟨f,g,?_,?_⟩, map_rel_iff' := ?_ }
  · intro x
    cases x <;> rfl
  · intro x
    cases x <;> rfl
  · intro x y
    cases x <;> cases y <;> rfl

/-- Relabel an actual finite edgeless clique by its two discrete vertices. -/
noncomputable def edgelessCliqueBoolHomeomorph {W : Type*} [Finite W] [DecidableEq W]
    (G : SimpleGraph W) (hG : ∀ v w, ¬G.Adj v w) (e : W ≃ Bool) :
    geometricRealization (cliqueComplex G) ≃ₜ Bool := by
  letI : TopologicalSpace W := ⊥
  letI : DiscreteTopology W := ⟨rfl⟩
  let e' : W ≃ₜ Bool := ⟨e,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  exact (edgelessCliqueHomeomorph G hG).trans e'

/-- Old vertices remain distinct from a genuinely new nonstar midpoint. -/
def subdivisionStageDeleteMap {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet)
    (he : e∉T) (hr : r∉e.1) : SubdivisionStageVertex G r T →
      {x : SubdivisionStageVertex G r (insert e T) // x≠subdivisionStageNewVertex G r T e} := by
  intro x
  refine ⟨subdivisionStageInclusion G r (Finset.subset_insert e T) x,?_⟩
  cases x with
  | inl v => intro h; cases h
  | inr f =>
    intro h
    have hf : f.1=e := congrArg Subtype.val (Sum.inr.inj h)
    rcases f.2 with hroot|hT
    · exact hr (hf ▸ hroot)
    · exact he (hf ▸ hT)

theorem subdivisionStageDeleteMap_bijective {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet)
    (he : e∉T) (hr : r∉e.1) : Function.Bijective (subdivisionStageDeleteMap G r T e he hr) := by
  constructor
  · intro x y h
    apply subdivisionStageInclusion_injective G r (Finset.subset_insert e T)
    exact congrArg Subtype.val h
  · rintro ⟨x,hx⟩
    cases x with
    | inl v => exact ⟨.inl v,Subtype.ext rfl⟩
    | inr f =>
      have hf : r∈f.1.1 ∨ f.1∈T := by
        rcases f.2 with hroot|hT
        · exact Or.inl hroot
        · rcases Finset.mem_insert.mp hT with hfe|hf
          · exact False.elim (hx (congrArg Sum.inr (Subtype.ext hfe)))
          · exact Or.inr hf
      exact ⟨.inr ⟨f.1,hf⟩,Subtype.ext rfl⟩

/-- Deleting the new midpoint is exactly the preceding selected-incidence graph. -/
noncomputable def subdivisionStageDeleteIso {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet)
    (he : e∉T) (hr : r∉e.1) : subdivisionStageGraph G r T ≃g
      (subdivisionStageGraph G r (insert e T)).induce
        {x | x≠subdivisionStageNewVertex G r T e} where
  toEquiv := Equiv.ofBijective (subdivisionStageDeleteMap G r T e he hr)
    (subdivisionStageDeleteMap_bijective G r T e he hr)
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> rfl

abbrev SubdivisionNewLink {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet) :=
  {x : {x : SubdivisionStageVertex G r (insert e T) // x≠subdivisionStageNewVertex G r T e} //
    (subdivisionStageGraph G r (insert e T)).Adj (subdivisionStageNewVertex G r T e) x.1}

/-- Either endpoint is an actual old vertex in the new midpoint's link. -/
def subdivisionNewLinkVertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet)
    (v : V) (hv : v∈e.1) : SubdivisionNewLink G r T e :=
  ⟨⟨.inl v,by intro h; cases h⟩,hv⟩

/-- An ordered choice of the two endpoints labels the actual link by Bool. -/
def subdivisionNewLinkBoolMap {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet)
    (a b : V) (heq : e.1=s(a,b)) : Bool → SubdivisionNewLink G r T e
  | false => subdivisionNewLinkVertex G r T e a (heq.symm ▸ Sym2.mem_mk_left a b)
  | true => subdivisionNewLinkVertex G r T e b (heq.symm ▸ Sym2.mem_mk_right a b)

theorem subdivisionNewLinkBoolMap_bijective {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet)
    (a b : V) (heq : e.1=s(a,b)) : Function.Bijective (subdivisionNewLinkBoolMap G r T e a b heq) := by
  have hab : a≠b := G.ne_of_adj (by simpa only [heq,SimpleGraph.mem_edgeSet] using e.2)
  constructor
  · intro x y h
    cases x <;> cases y
    · rfl
    · have hh := congrArg (fun z : SubdivisionNewLink G r T e => z.1.1) h
      exact False.elim (hab (Sum.inl.inj hh))
    · have hh := congrArg (fun z : SubdivisionNewLink G r T e => z.1.1) h
      exact False.elim (hab (Sum.inl.inj hh).symm)
    · rfl
  · rintro ⟨⟨x,hx⟩,ha⟩
    cases x with
    | inl v =>
      change v∈e.1 at ha
      rw [heq,Sym2.mem_iff] at ha
      rcases ha with rfl|rfl
      · exact ⟨false,Subtype.ext (Subtype.ext rfl)⟩
      · exact ⟨true,Subtype.ext (Subtype.ext rfl)⟩
    | inr f => exact False.elim ha

/-- The new midpoint's actual clique link is exactly a discrete two-point space. -/
noncomputable def subdivisionNewLinkHomeomorph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (T : Finset G.edgeSet) (e : G.edgeSet) :
    geometricRealization (cliqueComplex
      (((subdivisionStageGraph G r (insert e T)).induce
        {x | x≠subdivisionStageNewVertex G r T e}).induce
          {x | (subdivisionStageGraph G r (insert e T)).Adj
            (subdivisionStageNewVertex G r T e) x.1})) ≃ₜ Bool := by
  classical
  apply Classical.choice
  obtain ⟨a,b,heq⟩ : ∃ a b : V,e.1=s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) e.1
  let f := subdivisionNewLinkBoolMap G r T e a b heq
  have hf := subdivisionNewLinkBoolMap_bijective G r T e a b heq
  refine ⟨?_⟩
  apply edgelessCliqueBoolHomeomorph _ _ (Equiv.ofBijective f hf).symm
  intro x y
  obtain ⟨u,rfl⟩ := hf.2 x
  obtain ⟨v,rfl⟩ := hf.2 y
  cases u <;> cases v <;> exact not_false

/-- The empty selected stage is precisely the retained subdivided spanning star. -/
noncomputable def subdivisionStageEmptyIso {V : Type*} (G : SimpleGraph V) (r : V) :
    subdivisionStageGraph G r ∅ ≃g subdivisionStarGraph G r := by
  let f : SubdivisionStageVertex G r ∅ → V⊕SubdivisionStarEdge G r
    | .inl v => .inl v
    | .inr e => .inr ⟨e.1,e.2.resolve_right (Finset.notMem_empty _)⟩
  let g : V⊕SubdivisionStarEdge G r → SubdivisionStageVertex G r ∅
    | .inl v => .inl v
    | .inr e => .inr ⟨e.1,Or.inl e.2⟩
  refine { toEquiv := ⟨f,g,?_,?_⟩, map_rel_iff' := ?_ }
  · intro x
    cases x <;> rfl
  · intro x
    cases x <;> rfl
  · intro x y
    cases x <;> cases y <;> rfl

/-- Each selected nonstar midpoint contributes a circle, starting from the
actual contractible subdivided spanning star. No external graph model. -/
theorem subdivisionStage_hasCircleBouquetModel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) (T : Finset G.edgeSet)
    (hT : ∀ e∈T,r∉e.1) :
    HasHomotopyModel (SphereBouquet 1) (cliqueComplex (subdivisionStageGraph G r T)) := by
  classical
  revert hT
  induction T using Finset.induction_on with
  | empty =>
    intro _
    let : ContractibleSpace (geometricRealization (cliqueComplex (subdivisionStarGraph G r))) :=
      subdivisionStar_contractible G r hcl
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit
      (geometricRealization (cliqueComplex (subdivisionStarGraph G r)))
    refine ⟨0,⟨?_⟩⟩
    exact (realizationHomeomorphOfIso
      (cliqueComplexIsoOfGraphIso (subdivisionStageEmptyIso G r))).toHomotopyEquiv.trans e
  | @insert e T he ih =>
    intro hT
    have hr : r∉e.1 := hT e (Finset.mem_insert_self e T)
    have hOld : ∀ f∈T,r∉f.1 := fun f hf => hT f (Finset.mem_insert_of_mem hf)
    obtain ⟨n,⟨eModel⟩⟩ := ih hOld
    let H := subdivisionStageGraph G r (insert e T)
    let p := subdivisionStageNewVertex G r T e
    let K := H.induce {x | x≠p}
    let N : Set {x : SubdivisionStageVertex G r (insert e T) // x≠p} := {x | H.Adj p x.1}
    let eOld : geometricRealization (cliqueComplex K) ≃ₕ SphereBouquet 1 n :=
      (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
        (subdivisionStageDeleteIso G r T e he hr))).symm.toHomotopyEquiv.trans eModel
    let eLink : geometricRealization (cliqueComplex (K.induce N)) ≃ₜ Bool :=
      subdivisionNewLinkHomeomorph G r T e
    let eAttach := twoPointAttachmentCircleModelEquiv K N n eOld eLink
    refine ⟨n+1,⟨?_⟩⟩
    exact (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
      (attachVertexGraphDeletionIso H p))).symm.toHomotopyEquiv.trans eAttach

/-- The actual one-dimensional clique complex of any nonempty complete
root has a circle-bouquet model, built by actual subdivision and attachments. -/
theorem completeRootOneSkeleton_hasCircleBouquetModel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (hcl : G.IsClique Set.univ) :
    HasHomotopyModel (SphereBouquet 1) (cliqueSkeleton G 1) := by
  classical
  obtain ⟨n,⟨e⟩⟩ := subdivisionStage_hasCircleBouquetModel G r hcl (subdivisionNonstarEdges G r)
    (fun f hf => (mem_subdivisionNonstarEdges G r f).mp hf)
  refine ⟨n,⟨?_⟩⟩
  exact (edgeSubdivisionHomeomorph G).symm.toHomotopyEquiv.trans
    ((realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso
      (subdivisionStageFullIso G r))).symm.toHomotopyEquiv.trans e)

/-- Public complete-graph specialization used by the chordal skeleton induction. -/
theorem completeGraphOneSkeleton_hasCircleBouquetModel (V : Type*)
    [Fintype V] [DecidableEq V] [Nonempty V] :
    HasHomotopyModel (SphereBouquet 1) (cliqueSkeleton (⊤ : SimpleGraph V) 1) := by
  classical
  apply completeRootOneSkeleton_hasCircleBouquetModel (⊤ : SimpleGraph V) (Classical.choice ‹Nonempty V›)
  intro v _ w _ hvw
  exact hvw

end DaisyRips
