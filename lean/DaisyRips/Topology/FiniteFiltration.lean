/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.ChordalSkeleton
import DaisyRips.Topology.AttachmentModels
import DaisyRips.Topology.ModelMapsNull
import DaisyRips.Topology.DeletionLinkSplitting
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Set.Card

open Finset Set SimpleGraph ContinuousMap Convexity
open scoped symmDiff Classical

universe u

namespace DaisyRips

/-- The actual scale-two Rips graph on the members of a Boolean family. -/
def scaleTwoRipsGraph {α : Type*} [DecidableEq α] (D : Set (Finset α)) : SimpleGraph D where
  Adj A B := A≠B ∧ ((A.1∆B.1).card≤2)
  symm.symm A B h := ⟨h.1.symm,by simpa only [symmDiff_comm] using h.2⟩
  loopless.irrefl A h := h.1 rfl

/-- Its actual flag complex is the scale-two Vietoris--Rips complex. -/
def scaleTwoRipsComplex {α : Type*} [DecidableEq α] (D : Set (Finset α)) :
    AbstractSimplicialComplex D := cliqueComplex (scaleTwoRipsGraph D)

/-- The local highest-changed-bit condition is exactly strict colex order. -/
theorem hasTopIn_symmDiff_iff_colex_lt {α : Type*} [LinearOrder α] (S T : Finset α) :
    HasTopIn S (T∆S) ↔ toColex T<toColex S := by
  constructor
  · rintro ⟨m,hm,hmS,hmax⟩
    have hne : T≠S := by intro h;subst T;simp at hm
    apply Finset.Colex.toColex_lt_toColex_iff_max'_mem.mpr
    refine ⟨hne,?_⟩
    have heq : (T∆S).max' (symmDiff_nonempty.mpr hne)=m :=
      (Finset.max'_eq_iff _ _ m).mpr ⟨hm,hmax⟩
    rw [heq]
    exact hmS
  · intro h
    obtain ⟨hne,hm⟩ := Finset.Colex.toColex_lt_toColex_iff_max'_mem.mp h
    exact ⟨_,Finset.max'_mem _ _,hm,fun x hx=>Finset.le_max' _ x hx⟩

/-- The binary weight on a finite set of coordinate indices. -/
def binaryWeight (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i

theorem binaryWeight_le_iff_colex_le (S T : Finset ℕ) :
    binaryWeight S ≤ binaryWeight T ↔ toColex S ≤ toColex T :=
  Finset.geomSum_le_geomSum_iff_toColex_le_toColex le_rfl

theorem binaryWeight_lt_iff_colex_lt (S T : Finset ℕ) :
    binaryWeight S < binaryWeight T ↔ toColex S < toColex T :=
  Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl

/-- A nonempty flip decreases the binary weight exactly when it removes
its greatest index. -/
theorem binaryWeight_flip_lt_iff_max_mem (S F : Finset ℕ) (hF : F.Nonempty) :
    binaryWeight (S ∆ F) < binaryWeight S ↔ F.max' hF ∈ S := by
  rw [binaryWeight_lt_iff_colex_lt, ← hasTopIn_symmDiff_iff_colex_lt,
    symmDiff_symmDiff_self']
  constructor
  · rintro ⟨m, hm, hmS, hmMax⟩
    rwa [(Finset.max'_eq_iff _ _ _).mpr ⟨hm, hmMax⟩]
  · intro hm
    exact ⟨_, Finset.max'_mem _ _, hm, fun i hi => Finset.le_max' _ i hi⟩

/-- The subfamily at the stage when `S` is added in binary order. -/
def binaryPrefix (D : Set (Finset ℕ)) (S : Finset ℕ) : Set (Finset ℕ) :=
  {T | T ∈ D ∧ binaryWeight T ≤ binaryWeight S}

private def prefixEarlierLinkIso {α : Type*} [LinearOrder α]
    {D P : Set (Finset α)} {S : Finset α}
    (hP : ∀ T, T ∈ P ↔ T ∈ D ∧ toColex T ≤ toColex S) (hS : S ∈ D) :
    earlierLinkGraph D S ≃g
      (scaleTwoRipsGraph P).induce
        {v | v ≠ ⟨S, (hP S).mpr ⟨hS, le_rfl⟩⟩ ∧
          insert ⟨S, (hP S).mpr ⟨hS, le_rfl⟩⟩ ({v} : Finset P) ∈ scaleTwoRipsComplex P} := by
  let G := scaleTwoRipsGraph P
  let a : P := ⟨S, (hP S).mpr ⟨hS, le_rfl⟩⟩
  let e : EarlierLinkVertex D S ≃ LinkVertex (cliqueComplex G) a :=
    { toFun := fun T => by
        obtain ⟨hT, hne, hdist, htop⟩ := T.2
        have hlt := (hasTopIn_symmDiff_iff_colex_lt S T.1).mp htop
        let v : P := ⟨T.1, (hP _).mpr ⟨hT, hlt.le⟩⟩
        refine ⟨v, (mem_cliqueLinkVertex_iff_adj G a v).mpr ⟨?_, ?_⟩⟩
        · exact fun h => hne (congrArg Subtype.val h.symm)
        · simpa only [symmDiff_comm T.1 S] using hdist
      invFun := fun T => by
        have h := (mem_cliqueLinkVertex_iff_adj G a T.1).mp T.2
        have hne : T.1.1 ≠ S := fun he => T.2.1 (Subtype.ext he)
        obtain ⟨hT, hle⟩ := (hP _).mp T.1.2
        have hlt := lt_of_le_of_ne hle (fun he => hne (toColex.injective he))
        exact ⟨T.1.1, hT, hne, by simpa only [symmDiff_comm T.1.1 S] using h.2,
          (hasTopIn_symmDiff_iff_colex_lt S _).mpr hlt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e, ?_⟩
  intro T U
  change ((e T).1 ≠ (e U).1 ∧ (T.1 ∆ U.1).card ≤ 2) ↔
    (T ≠ U ∧ (T.1 ∆ U.1).card ≤ 2)
  exact and_congr_left' (not_congr (Subtype.val_injective.eq_iff.trans e.injective.eq_iff))

/-- The actual simplicial link at a colex-prefix stage is the earlier-link complex. -/
noncomputable def scaleTwoPrefixLinkIsoEarlierLink {α : Type*} [LinearOrder α]
    {D P : Set (Finset α)} {S : Finset α}
    (hP : ∀ T, T ∈ P ↔ T ∈ D ∧ toColex T ≤ toColex S) (hS : S ∈ D) :
    AbstractComplexIso
      (vertexLink (scaleTwoRipsComplex P) ⟨S, (hP S).mpr ⟨hS, le_rfl⟩⟩)
      (earlierLinkComplex D S) := by
  rw [scaleTwoRipsComplex, vertexLink_cliqueComplex_eq]
  exact cliqueComplexIsoOfGraphIso (prefixEarlierLinkIso hP hS).symm

/-- The actual link at the binary prefix stage is isomorphic to the clique
complex of the auxiliary line graph. -/
noncomputable def binaryPrefixLinkIsoAuxLineClique {D : Set (Finset ℕ)} {S : Finset ℕ}
    (hD : DownClosed D) (hS : S ∈ D) :
    AbstractComplexIso
      (vertexLink (scaleTwoRipsComplex (binaryPrefix D S)) ⟨S, hS, le_rfl⟩)
      (auxLineCliqueComplex D S) := by
  have hP (T : Finset ℕ) : T ∈ binaryPrefix D S ↔ T ∈ D ∧ toColex T ≤ toColex S :=
    and_congr_right (fun _ => binaryWeight_le_iff_colex_le T S)
  rw [scaleTwoRipsComplex, vertexLink_cliqueComplex_eq]
  exact cliqueComplexIsoOfGraphIso
    ((lineGraphIsoEarlierLink hD hS).trans (prefixEarlierLinkIso hP hS)).symm

/-- Erasing a colex-greatest member of a downset preserves down-closedness.
A subset can equal the erased member only if the old member did too. -/
theorem downClosed_delete_colex_greatest {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} (hD : DownClosed D) (S : Finset α)
    (hmax : ∀ T∈D,toColex T≤toColex S) : DownClosed {T | T∈D ∧ T≠S} := by
  intro A B hA hBA
  refine ⟨hD hA.1 hBA,?_⟩
  intro hBS
  subst B
  have hle : toColex S≤toColex A := Finset.Colex.toColex_le_toColex_of_subset hBA
  have heq : toColex A=toColex S := le_antisymm (hmax A hA.1) hle
  exact hA.2 (toColex.injective heq)

/-- Every other member of a finite colex-bounded family is genuinely earlier. -/
theorem colex_lt_of_greatest_of_ne {α : Type*} [LinearOrder α]
    {D : Set (Finset α)} (S : Finset α) (hmax : ∀ T∈D,toColex T≤toColex S)
    {T : Finset α} (hT : T∈D) (hne : T≠S) : toColex T<toColex S :=
  lt_of_le_of_ne (hmax T hT) (fun h=>hne (toColex.injective h))

/-- The actual deletion graph is the same metric graph on the smaller family. -/
def scaleTwoRipsDeleteIso {α : Type*} [DecidableEq α]
    (D : Set (Finset α)) (S : D) :
    (scaleTwoRipsGraph D).induce {x | x≠S} ≃g
      scaleTwoRipsGraph {T | T∈D ∧ T≠S.1} where
  toEquiv :=
    { toFun := fun x=>⟨x.1.1,x.1.2,fun h=>x.2 (Subtype.ext h)⟩
      invFun := fun x=>⟨⟨x.1,x.2.1⟩,fun h=>x.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      apply Subtype.ext
      exact congrArg (fun z : D=>z.1) he
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      apply Subtype.ext
      exact congrArg (fun z : {T : Finset α | T∈D ∧ T≠S.1}=>z.1) he


/-- Actual earlier-neighbor vertices at the colex greatest stage are exactly
the already modeled earlier Rips-link vertices. -/
def scaleTwoEarlierNeighborVertex {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : D) (hmax : ∀ T∈D,toColex T≤toColex S.1)
    (x : {x : {x : D // x≠S} // (scaleTwoRipsGraph D).Adj S x.1}) :
    EarlierLinkVertex D S.1 := by
  have hne : x.1.1.1≠S.1 := fun h=>x.1.2 (Subtype.ext h)
  exact ⟨x.1.1.1,x.1.1.2,hne,by simpa only [symmDiff_comm] using x.2.2,
    (hasTopIn_symmDiff_iff_colex_lt S.1 x.1.1.1).mpr
      (colex_lt_of_greatest_of_ne S.1 hmax x.1.1.2 hne)⟩

/-- The genuine induced neighbor graph of the final vertex is the earlier
link graph. The colex hypothesis is proved by finite maximization below. -/
def scaleTwoEarlierNeighborIso {α : Type*} [LinearOrder α]
    (D : Set (Finset α)) (S : D) (hmax : ∀ T∈D,toColex T≤toColex S.1) :
    ((scaleTwoRipsGraph D).induce {x | x≠S}).induce
      {x | (scaleTwoRipsGraph D).Adj S x.1} ≃g earlierLinkGraph D S.1 where
  toEquiv :=
    { toFun := scaleTwoEarlierNeighborVertex D S hmax
      invFun := fun T=>
        ⟨⟨⟨T.1,T.2.1⟩,fun h=>T.2.2.1 (congrArg Subtype.val h)⟩,
          ⟨fun h=>T.2.2.1 ((congrArg Subtype.val h).symm),
            by simpa only [symmDiff_comm] using T.2.2.2.1⟩⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      apply Subtype.ext
      exact congrArg (fun z : D=>z.1) he
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      apply Subtype.ext
      exact congrArg (fun z : EarlierLinkVertex D S.1=>z.1) he

/-- The remaining binary family has a strictly smaller actual finite size. -/
theorem downset_delete_ncard_lt {α : Type*} [Fintype α]
    (D : Set (Finset α)) (S : D) : {T | T∈D ∧ T≠S.1}.ncard<D.ncard := by
  classical
  apply Set.ncard_lt_ncard _ (Set.toFinite D)
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ h=>h.1,?_⟩
  intro he
  have hs : S.1∈{T | T∈D ∧ T≠S.1} := he.symm ▸ S.2
  exact hs.2 rfl

private theorem downset_scaleTwo_model_aux {α : Type u} [LinearOrder α] [Fintype α]
    (hmaps : ModelMapsNull SphereBouquetTwo SphereBouquetThree) (n : ℕ) :
    ∀ D : Set (Finset α),D.ncard=n → DownClosed D → D.Nonempty →
      HasHomotopyModel SphereBouquetThree (scaleTwoRipsComplex D) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn hD hne
    classical
    let : Nonempty D := ⟨⟨Classical.choose hne,Classical.choose_spec hne⟩⟩
    obtain ⟨S,hSmax⟩ := Finite.exists_max (fun x : D=>toColex x.1)
    have hmax : ∀ T∈D,toColex T≤toColex S.1 := fun T hT=>hSmax ⟨T,hT⟩
    by_cases hSn : S.1.Nonempty
    · let E : Set (Finset α) := {T | T∈D ∧ T≠S.1}
      have hE : DownClosed E := downClosed_delete_colex_greatest hD S.1 hmax
      have hEn : E.Nonempty := by
        refine ⟨∅,hD S.2 (Finset.empty_subset _),?_⟩
        intro he
        exact hSn.ne_empty he.symm
      have hlt : E.ncard<n := by
        have hh := downset_delete_ncard_lt D S
        change E.ncard<D.ncard at hh
        omega
      have hOld : HasHomotopyModel SphereBouquetThree (scaleTwoRipsComplex E) :=
        ih E.ncard hlt E rfl hE hEn
      let G := scaleTwoRipsGraph D
      let K := G.induce {x | x≠S}
      let N : Set {x : D // x≠S} := {x | G.Adj S x.1}
      have hK : HasHomotopyModel SphereBouquetThree (cliqueComplex K) :=
        (hasHomotopyModel_isoInvariant SphereBouquetThree
          (cliqueComplexIsoOfGraphIso (scaleTwoRipsDeleteIso D S))).mpr hOld
      have hN : HasHomotopyModel SphereBouquetTwo (cliqueComplex (K.induce N)) :=
        (hasHomotopyModel_isoInvariant SphereBouquetTwo
          (cliqueComplexIsoOfGraphIso (scaleTwoEarlierNeighborIso D S hmax))).mpr
            (earlierLink_hasSphereBouquetTwo hD S.2 hSn)
      have hAttach := graphAttachment_hasSphereBouquetModel K N hK hN hmaps
      exact (hasHomotopyModel_isoInvariant SphereBouquetThree
        (cliqueComplexIsoOfGraphIso (attachVertexGraphDeletionIso G S))).mp hAttach
    · have hS0 : S.1=∅ := Finset.not_nonempty_iff_eq_empty.mp hSn
      have hAll (T : D) : T.1=∅ := by
        have hle := hmax T.1 T.2
        rw [hS0] at hle
        have hrev : toColex (∅ : Finset α)≤toColex T.1 :=
          Finset.Colex.toColex_le_toColex_of_subset (Finset.empty_subset _)
        exact toColex.injective (le_antisymm hle hrev)
      have hClique : (scaleTwoRipsGraph D).IsClique Set.univ := by
        intro A _ B _ hAB
        exact False.elim (hAB (Subtype.ext ((hAll A).trans (hAll B).symm)))
      let : ContractibleSpace (geometricRealization (scaleTwoRipsComplex D)) :=
        cliqueRealization_contractible _ hClique S
      exact hasSphereBouquetModel_of_contractible 3 (scaleTwoRipsComplex D)

/-- Actual finite Boolean-downset filtration, with precisely the remaining
model-map nullhomotopy premise. Every link model and graph attachment used
by the induction is already proved and supplies an actual space/map. -/
theorem scaleTwoRips_hasSphereBouquetModel_of_modelMapsNull
    {α : Type u} [LinearOrder α] [Fintype α]
    (hmaps : ModelMapsNull SphereBouquetTwo SphereBouquetThree)
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    HasHomotopyModel SphereBouquetThree (scaleTwoRipsComplex D) :=
  downset_scaleTwo_model_aux hmaps D.ncard D rfl hD hne

/-- The actual scale-two Rips complex of a nonempty finite Boolean downset
is homotopy equivalent to a finite bouquet of ordinary Euclidean S3s.
There are no external local-topology/model/nullhomotopy hypotheses. -/
theorem scaleTwoRips_hasSphereBouquetModel
    {α : Type u} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    HasHomotopyModel SphereBouquetThree (scaleTwoRipsComplex D) :=
  scaleTwoRips_hasSphereBouquetModel_of_modelMapsNull concreteSphereBouquet_modelMapsNull hD hne

/-- The ground-set order is a proof device and can be chosen on any finite
ground set. The resulting Rips graph/complex uses only symmetric difference. -/
theorem finiteDownset_scaleTwoRips_hasSphereBouquetModel
    {α : Type u} [Finite α] [DecidableEq α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    HasHomotopyModel SphereBouquetThree (scaleTwoRipsComplex D) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : LinearOrder α := (Fintype.equivFin α).linearOrder
  exact scaleTwoRips_hasSphereBouquetModel hD hne

end DaisyRips
