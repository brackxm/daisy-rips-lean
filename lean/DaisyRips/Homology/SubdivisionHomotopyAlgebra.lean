/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DaisyRips

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The preceding degree equation makes the next subdivision homotopy
residual a cycle, using only the actual chain-map equation and d squared zero. -/
theorem chainMapResidual_cycle_of_previous
    {K : ChainComplex C ℕ} (f : K ⟶ K) (a b c : ℕ)
    (h : K.X b ⟶ K.X a) (k : K.X c ⟶ K.X b)
    (hprev : f.f b=K.d b c ≫ k+h ≫ K.d a b+𝟙 (K.X b)) :
    (f.f a-𝟙 (K.X a)-K.d a b ≫ h) ≫ K.d a b=0 := by
  rw [Preadditive.sub_comp,Preadditive.sub_comp,Category.id_comp,f.comm a b,hprev]
  simp only [Preadditive.comp_add,←Category.assoc,K.d_comp_d a b c,
    CategoryTheory.Limits.zero_comp,Category.comp_id,zero_add]
  abel

theorem subdivisionResidual_cycle
    {K : ChainComplex C ℕ} (f : K ⟶ K) (n : ℕ) (_hn : 0<n)
    (h : K.X (n-1) ⟶ K.X n) (k : K.X (n-2) ⟶ K.X (n-1))
    (hprev : f.f (n-1)=K.d (n-1) (n-2) ≫ k+h ≫ K.d n (n-1)+𝟙 (K.X (n-1))) :
    (f.f n-𝟙 (K.X n)-K.d n (n-1) ≫ h) ≫ K.d n (n-1)=0 :=
  chainMapResidual_cycle_of_previous f n (n-1) (n-2) h k hprev

/-- The successor form avoids all truncated-index transports in the
actual universal recursion. -/
theorem subdivisionResidual_cycle_succ
    {K : ChainComplex C ℕ} (f : K ⟶ K) (n : ℕ)
    (h : K.X (n+1) ⟶ K.X (n+2)) (k : K.X n ⟶ K.X (n+1))
    (hprev : f.f (n+1)=K.d (n+1) n ≫ k+h ≫ K.d (n+2) (n+1)+𝟙 (K.X (n+1))) :
    (f.f (n+2)-𝟙 (K.X (n+2))-K.d (n+2) (n+1) ≫ h) ≫ K.d (n+2) (n+1)=0 :=
  chainMapResidual_cycle_of_previous f (n+2) (n+1) n h k hprev

theorem subdivisionResidual_cycle_one
    {K : ChainComplex C ℕ} (f : K ⟶ K) (hf : f.f 0=𝟙 (K.X 0))
    (h : K.X 0 ⟶ K.X 1) (hh : h=0) :
    (f.f 1-𝟙 (K.X 1)-K.d 1 0 ≫ h) ≫ K.d 1 0=0 := by
  rw [hh,CategoryTheory.Limits.comp_zero,sub_zero,Preadditive.sub_comp,
    Category.id_comp,f.comm 1 0,hf,Category.comp_id,sub_self]

/-- Extend degree-raising maps by zero outside the actual homotopy shape. -/
noncomputable def degreeRaisingComponent {K : ChainComplex C ℕ}
    (T : ∀ n,K.X n ⟶ K.X (n+1)) (i j : ℕ) : K.X i ⟶ K.X j :=
  if h : i+1=j then T i ≫ (K.XIsoOfEq h).hom else 0

@[simp] theorem degreeRaisingComponent_succ {K : ChainComplex C ℕ}
    (T : ∀ n,K.X n ⟶ K.X (n+1)) (i : ℕ) : degreeRaisingComponent T i (i+1)=T i := by
  simp [degreeRaisingComponent]

/-- Package proved degree equations into an actual chain homotopy. The
actual subdivision construction must supply these equations separately. -/
noncomputable def homotopyOfSubdivisionDegreeEquations
    {K : ChainComplex C ℕ} (f : K ⟶ K) (T : ∀ n,K.X n ⟶ K.X (n+1))
    (hT : T 0=0) (hf : f.f 0=𝟙 (K.X 0))
    (hstep : ∀ n,f.f (n+1)=K.d (n+1) n ≫ T n+
      T (n+1) ≫ K.d (n+2) (n+1)+𝟙 (K.X (n+1))) :
    _root_.Homotopy f (𝟙 K) where
  hom := degreeRaisingComponent T
  zero i j hij := by
    change i+1≠j at hij
    simp [degreeRaisingComponent,hij]
  comm i := by
    cases i with
    | zero =>
      simpa only [HomologicalComplex.id_f,Homotopy.dNext_zero_chainComplex,
        Homotopy.prevD_chainComplex,degreeRaisingComponent_succ,hT,
        CategoryTheory.Limits.zero_comp,zero_add] using hf
    | succ n =>
      simpa only [HomologicalComplex.id_f,Homotopy.dNext_succ_chainComplex,
        Homotopy.prevD_chainComplex,degreeRaisingComponent_succ] using hstep n

end DaisyRips
