/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.BouquetSuspension

open ContinuousMap

namespace DaisyRips

/-- Replacing the forward map by an actually homotopic map preserves its
homotopy inverse, with both inverse homotopies constructed by composition. -/
noncomputable def homotopyEquivChangeForward {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (f : C(X,Y))
    (hf : f.Homotopic e.toFun) : X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := (Homotopic.comp (.refl e.invFun) hf).trans e.left_inv
  right_inv := (Homotopic.comp hf (.refl e.invFun)).trans e.right_inv

/-- The required part of homotopical two-out-of-six: invertibility of two
adjacent composites constructs an actual inverse for the first map. No
coherence relation between the supplied inverse homotopies is assumed. -/
noncomputable def homotopyEquivOfAdjacentComposites {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (u : C(A,B)) (v : C(B,C)) (w : C(C,D))
    (e : A ≃ₕ C) (he : e.toFun=v.comp u)
    (k : B ≃ₕ D) (hk : k.toFun=w.comp v) : A ≃ₕ B := by
  let t := k.invFun.comp w
  let r := e.invFun.comp v
  have L : (r.comp u).Homotopic (ContinuousMap.id A) := by
    simpa only [r,he,ContinuousMap.comp_assoc] using e.left_inv
  have R : ((v.comp u).comp e.invFun).Homotopic (ContinuousMap.id C) := by
    simpa only [he] using e.right_inv
  have S : (t.comp v).Homotopic (ContinuousMap.id B) := by
    simpa only [t,hk,ContinuousMap.comp_assoc] using k.left_inv
  have first : (u.comp r).Homotopic ((t.comp v).comp (u.comp r)) :=
    Homotopic.comp S.symm (.refl (u.comp r))
  have middle : ((t.comp v).comp (u.comp r)).Homotopic (t.comp v) :=
    Homotopic.comp (.refl t) (Homotopic.comp R (.refl v))
  exact ⟨u,r,L,first.trans (middle.trans S)⟩

end DaisyRips
