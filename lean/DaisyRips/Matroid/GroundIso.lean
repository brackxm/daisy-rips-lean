/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Tactic

@[expose] public section

open Set
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- A genuine isomorphism on ACTUAL matroid grounds. Its equivalence transports
the library matroid by mapEquiv, so off-ground ambient points are irrelevant. -/
structure MatroidGroundIso {α β : Type*} (M : Matroid α) (N : Matroid β) where
  toEquiv : M.E ≃ N.E
  map_eq : (M.restrictSubtype M.E).mapEquiv toEquiv = N.restrictSubtype N.E

theorem MatroidGroundIso.indep_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) (I : Set M.E) :
    (M.restrictSubtype M.E).Indep I ↔ (N.restrictSubtype N.E).Indep (e.toEquiv '' I) := by
  rw [← e.map_eq, Matroid.mapEquiv_indep_iff]
  simp

def MatroidGroundIso.ofIndepEquiv {α β : Type*} (M : Matroid α) (N : Matroid β)
    (e : M.E ≃ N.E)
    (h : ∀ I : Set M.E, (M.restrictSubtype M.E).Indep I ↔
      (N.restrictSubtype N.E).Indep (e '' I)) : MatroidGroundIso M N where
  toEquiv := e
  map_eq := by
    apply Matroid.ext_indep (by simp)
    intro I _
    rw [Matroid.mapEquiv_indep_iff]
    simpa using h (e.symm '' I)

def MatroidGroundIso.refl {α : Type*} (M : Matroid α) : MatroidGroundIso M M :=
  MatroidGroundIso.ofIndepEquiv M M (Equiv.refl _) (by intro I; simp)

def MatroidGroundIso.symm {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) : MatroidGroundIso N M :=
  MatroidGroundIso.ofIndepEquiv N M e.toEquiv.symm (by
    intro I
    simpa using (e.indep_iff (e.toEquiv.symm '' I)).symm)

def MatroidGroundIso.trans {α β γ : Type*} {M : Matroid α} {N : Matroid β} {P : Matroid γ}
    (e : MatroidGroundIso M N) (f : MatroidGroundIso N P) : MatroidGroundIso M P :=
  MatroidGroundIso.ofIndepEquiv M P (e.toEquiv.trans f.toEquiv) (by
    intro I
    have h := (e.indep_iff I).trans (f.indep_iff (e.toEquiv '' I))
    simpa only [Set.image_image, Equiv.coe_trans, Function.comp_def] using h)

theorem matroidMapEquiv_dual {α β : Type*} (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e)✶ = M✶.mapEquiv e := by
  simp only [Matroid.mapEquiv, Matroid.mapEmbedding, Matroid.map_dual]

def MatroidGroundIso.dual {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) : MatroidGroundIso M✶ N✶ where
  toEquiv := e.toEquiv
  map_eq := by
    have h := congrArg Matroid.dual e.map_eq
    rw [matroidMapEquiv_dual, Matroid.restrictSubtype_dual, Matroid.restrictSubtype_dual] at h
    exact h

theorem MatroidGroundIso.isBase_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : MatroidGroundIso M N) (B : Set M.E) :
    (M.restrictSubtype M.E).IsBase B ↔ (N.restrictSubtype N.E).IsBase (e.toEquiv '' B) := by
  rw [← e.map_eq, Matroid.mapEquiv_isBase_iff]
  simp

end

end DaisyRips
