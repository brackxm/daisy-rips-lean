/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.LinearMap.End

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DaisyRips

variable {R : Type u} [Ring R] {K : ChainComplex (ModuleCat.{v} R) ℕ}

/-- A cycle killed by a finite power of an actual chain endomorphism
homotopic to identity is an actual boundary. The proof constructs its
filler inductively; it assumes no exactness or homology-vanishing principle. -/
theorem cycle_boundary_of_nilpotent_homotopy (f : K ⟶ K)
    (H : Homotopy f (𝟙 K)) (n : ℕ) (c : K.X n)
    (hc : (K.d n (n-1)).hom c = 0) (k : ℕ)
    (hk : ((f.f n).hom ^ k) c = 0) :
    ∃ b : K.X (n+1), (K.d (n+1) n).hom b = c := by
  induction k generalizing c with
  | zero =>
    have hcz : c = 0 := by simpa using hk
    refine ⟨0, ?_⟩
    simpa only [map_zero] using hcz.symm
  | succ k ih =>
    have hfc : (K.d n (n-1)).hom ((f.f n).hom c) = 0 := by
      have h := congrArg (fun q : K.X n ⟶ K.X (n-1) => q.hom c) (f.comm n (n-1))
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hc, map_zero] using h
    rw [pow_succ, mul_apply_eq_comp] at hk
    obtain ⟨b, hb⟩ := ih ((f.f n).hom c) hfc hk
    have hh : (f.f n).hom c =
        (K.d (n+1) n).hom ((H.hom n (n+1)).hom c) + c := by
      have h := congrArg (fun q : K.X n ⟶ K.X n => q.hom c) (H.comm n)
      rw [dNext_nat K K n H.hom, Homotopy.prevD_chainComplex H.hom n,
        HomologicalComplex.id_f] at h
      simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, hc, map_zero, zero_add, ModuleCat.hom_id,
        LinearMap.id_apply] using h
    refine ⟨b - (H.hom n (n+1)).hom c, ?_⟩
    rw [map_sub, hb, hh]
    abel

/-- Degreewise local nilpotence together with an actual homotopy to identity
forces exactness of the genuine module chain complex, including degree zero. -/
theorem exactAt_of_locallyNilpotentHomotopy (f : K ⟶ K)
    (H : Homotopy f (𝟙 K))
    (hnil : ∀ n (c : K.X n), ∃ k : ℕ, ((f.f n).hom ^ k) c = 0)
    (n : ℕ) : K.ExactAt n := by
  have hn : (ComplexShape.down ℕ).next n = n-1 := by
    cases n with
    | zero => exact ChainComplex.next_nat_zero
    | succ n => simpa only [Nat.add_sub_cancel] using ChainComplex.next_nat_succ n
  rw [K.exactAt_iff' (n+1) n (n-1) (ChainComplex.prev ℕ n) hn,
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  obtain ⟨k, hk⟩ := hnil n c
  exact cycle_boundary_of_nilpotent_homotopy f H n c hc k hk

/-- This is vanishing of the actual library homology object. -/
theorem isZero_homology_of_locallyNilpotentHomotopy (f : K ⟶ K)
    (H : Homotopy f (𝟙 K))
    (hnil : ∀ n (c : K.X n), ∃ k : ℕ, ((f.f n).hom ^ k) c = 0)
    (n : ℕ) : IsZero (K.homology n) :=
  (exactAt_of_locallyNilpotentHomotopy f H hnil n).isZero_homology

end DaisyRips
