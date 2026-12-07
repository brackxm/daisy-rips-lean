/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.IntegralMayerVietoris
import DaisyRips.Homology.SingularHomologyBridge

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DaisyRips

/-- For an actual open cover with contractible intersection, the actual sum
of inclusion-induced homology maps is mono in every positive degree. -/
theorem integralOpenCoverSecond_mono (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V : Set X)] (n : ℕ) (hn : n ≠ 0) :
    Mono (integralMayerVietorisSecond X U V n) := by
  have hi : IsZero (integralCoverHomology (TopCat.of ↥(U ∩ V : Set X)) n) :=
    isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) n
      ↥(U ∩ V : Set X) hn
  exact (integralMayerVietoris_exactAtCover X U V hU hV hc n).mono_g
    (hi.eq_of_src _ 0)

/-- Vanishing one degree lower makes the genuine sum of inclusion-induced
maps epi. Both adjacent degrees are kept explicit. -/
theorem integralOpenCoverSecond_epi (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V : Set X)] (n m : ℕ)
    (h : m + 1 = n) (hm : m ≠ 0) :
    Epi (integralMayerVietorisSecond X U V n) := by
  have hi : IsZero (integralCoverHomology (TopCat.of ↥(U ∩ V : Set X)) m) :=
    isZero_singularHomology_of_contractible (ModuleCat.of ℤ ℤ) m
      ↥(U ∩ V : Set X) hm
  exact (integralMayerVietoris_exactAtSpace X U V hU hV hc n m h).epi_f
    (hi.eq_of_tgt _ 0)

theorem integralOpenCoverSecond_isIso (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V : Set X)] (n m : ℕ)
    (h : m + 1 = n) (hn : n ≠ 0) (hm : m ≠ 0) :
    IsIso (integralMayerVietorisSecond X U V n) := by
  let : Mono (integralMayerVietorisSecond X U V n) :=
    integralOpenCoverSecond_mono X U V hU hV hc n hn
  let : Epi (integralMayerVietorisSecond X U V n) :=
    integralOpenCoverSecond_epi X U V hU hV hc n m h hm
  exact isIso_of_mono_of_epi _

/-- Genuine integral singular homology additivity for the actual open
cover, not an assumed wedge or excision principle. -/
noncomputable def integralOpenCoverHomologyAdditivityIso
    (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V : Set X)] (n m : ℕ)
    (h : m + 1 = n) (hn : n ≠ 0) (hm : m ≠ 0) :
    integralCoverHomology X n ≅
      (integralCoverHomology (TopCat.of U) n ⊞ integralCoverHomology (TopCat.of V) n) := by
  let : IsIso (integralMayerVietorisSecond X U V n) :=
    integralOpenCoverSecond_isIso X U V hU hV hc n m h hn hm
  exact (asIso (integralMayerVietorisSecond X U V n)).symm

/-- The inverse is precisely the sum of the actual inclusion-induced maps. -/
@[simp] theorem integralOpenCoverHomologyAdditivityIso_inv
    (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    [ContractibleSpace ↥(U ∩ V : Set X)] (n m : ℕ)
    (h : m + 1 = n) (hn : n ≠ 0) (hm : m ≠ 0) :
    (integralOpenCoverHomologyAdditivityIso X U V hU hV hc n m h hn hm).inv =
      integralMayerVietorisSecond X U V n := rfl

end DaisyRips
