/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.K4LineSphere

open ContinuousMap Convexity Set

namespace DaisyRips

/-- The d-skeleton of a graph's clique complex, using actual finite faces. -/
def cliqueSkeleton {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d : ℕ) :
    AbstractSimplicialComplex V where
  faces := {S | S.Nonempty ∧ G.IsClique (S : Set V) ∧ S.card≤d+1}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨hS.1,?_⟩
    intro T hTS hT
    exact ⟨hT,hS.2.1.subset hTS,(Finset.card_le_card hTS).trans hS.2.2⟩
  singleton_mem v := ⟨Finset.singleton_nonempty _,by simp,by simp⟩

@[simp] theorem mem_cliqueSkeleton {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (S : Finset V) :
    S∈cliqueSkeleton G d ↔ S.Nonempty ∧ G.IsClique (S : Set V) ∧ S.card≤d+1 := Iff.rfl

/-- Drop the independent cone apex from a finite set of cone vertices. -/
def coneDrop {V : Type*} (S : Finset (Option V)) : Finset V :=
  S.filterMap id (by
    intro a b c ha hb
    cases a <;> cases b <;> simp_all)

@[simp] theorem mem_coneDrop {V : Type*} (S : Finset (Option V)) (v : V) :
    v∈coneDrop S ↔ some v∈S := by simp [coneDrop]

theorem coneDrop_mono {V : Type*} {S T : Finset (Option V)} (h : S⊆T) : coneDrop S⊆coneDrop T := by
  intro v hv
  exact (mem_coneDrop T v).mpr (h ((mem_coneDrop S v).mp hv))

@[simp] theorem coneDrop_singleton_none {V : Type*} : coneDrop ({none} : Finset (Option V))=∅ := by
  ext v
  simp

@[simp] theorem coneDrop_singleton_some {V : Type*} (v : V) : coneDrop ({some v} : Finset (Option V))={v} := by
  ext w
  simp

@[simp] theorem coneDrop_insert_none {V : Type*} [DecidableEq V] (S : Finset (Option V)) :
    coneDrop (insert none S)=coneDrop S := by
  ext v
  simp

@[simp] theorem coneDrop_image_some {V : Type*} [DecidableEq V] (S : Finset V) :
    coneDrop (S.image Option.some)=S := by
  ext v
  simp

/-- The actual simplicial cone over an arbitrary abstract complex, retaining
its own apex even for an empty base vertex type. -/
def abstractConeComplex {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (Option V) where
  faces := {S | S.Nonempty ∧ (coneDrop S=∅ ∨ coneDrop S∈K)}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨hS.1,?_⟩
    intro T hTS hT
    refine ⟨hT,?_⟩
    rcases hS.2 with he|hf
    · exact Or.inl (Finset.subset_empty.mp (he ▸ coneDrop_mono hTS))
    · by_cases he : coneDrop T=∅
      · exact Or.inl he
      · exact Or.inr ((K.isRelLowerSet_faces hf).2 (coneDrop_mono hTS) (Finset.nonempty_iff_ne_empty.mpr he))
  singleton_mem v := by
    cases v with
    | none => exact ⟨Finset.singleton_nonempty _,Or.inl coneDrop_singleton_none⟩
    | some v => exact ⟨Finset.singleton_nonempty _,Or.inr (by rw [coneDrop_singleton_some];exact K.singleton_mem v)⟩

@[simp] theorem mem_abstractConeComplex {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (S : Finset (Option V)) :
    S∈abstractConeComplex K ↔ S.Nonempty ∧ (coneDrop S=∅ ∨ coneDrop S∈K) := Iff.rfl

theorem abstractConeComplex_insert_apex {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) {S : Finset (Option V)} (hS : S∈abstractConeComplex K) :
    insert none S∈abstractConeComplex K := by
  exact ⟨Finset.insert_nonempty _ _,by simpa using hS.2⟩

theorem abstractConeComplex_some_face_iff {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (S : Finset V) :
    S.image Option.some∈abstractConeComplex K ↔ S∈K := by
  simp only [mem_abstractConeComplex,Finset.image_nonempty,coneDrop_image_some]
  constructor
  · rintro ⟨hne,he|hf⟩
    · exact False.elim (hne.ne_empty he)
    · exact hf
  · intro h
    exact ⟨(K.isRelLowerSet_faces h).1,Or.inr h⟩

/-- The cone over the graph's one-dimensional complex has at most two old
vertices per face, even when that graph contains filled clique triangles. -/
theorem coneOneSkeleton_face_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset (Option V)) :
    S∈abstractConeComplex (cliqueSkeleton G 1) ↔
      S.Nonempty ∧ G.IsClique (coneDrop S : Set V) ∧ (coneDrop S).card≤2 := by
  constructor
  · rintro ⟨hne,he|hf⟩
    · refine ⟨hne,?_,?_⟩ <;> simp [he]
    · exact ⟨hne,hf.2.1,hf.2.2⟩
  · rintro ⟨hne,hc,hcard⟩
    refine ⟨hne,?_⟩
    by_cases he : coneDrop S=∅
    · exact Or.inl he
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr he,hc,hcard⟩

/-- Explicit contraction of the actual arbitrary-complex cone to its apex. -/
noncomputable def abstractConeRealizationContraction {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) :
    Homotopy (ContinuousMap.id (geometricRealization (abstractConeComplex K)))
      (ContinuousMap.const _ (realizationVertex (abstractConeComplex K) none)) :=
  realizationConeHomotopy (abstractConeComplex K) none (ContinuousMap.id _)
    (fun x => abstractConeComplex_insert_apex K x.2)

instance abstractConeRealization_contractible {V : Type*} [DecidableEq V] [Finite V]
    (K : AbstractSimplicialComplex V) : ContractibleSpace (geometricRealization (abstractConeComplex K)) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨realizationVertex (abstractConeComplex K) none,⟨abstractConeRealizationContraction K⟩⟩

end DaisyRips
