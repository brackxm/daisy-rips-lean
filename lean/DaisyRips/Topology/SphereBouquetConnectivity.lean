/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CountedFiltration
import DaisyRips.Topology.SpherePathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc

open ContinuousMap Set Function MeasureTheory Module
open scoped unitInterval Topology Topology.Homotopy ContDiff ENNReal

namespace DaisyRips

noncomputable section

private def cubeProjection (m : ℕ) : C(Fin m → ℝ, I^ (Fin m)) :=
  ⟨fun x i => Set.projIcc 0 1 zero_le_one (x i),
    continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)⟩

private abbrev cubeCoordinates {m : ℕ} (x : I^ (Fin m)) : Fin m → ℝ :=
  fun i => (x i : ℝ)

private theorem cubeProjection_coordinates {m : ℕ} (x : I^ (Fin m)) :
    cubeProjection m (cubeCoordinates x) = x := by
  funext i
  exact Set.projIcc_of_mem zero_le_one (x i).2

/-- A map from a cube of dimension below `d` to the actual `d`-sphere
contracts while fixing the original preimage of the chosen point.
Clamping the coordinates lets the approximation and dimension bound take
place in a real vector space. -/
theorem cube_sphere_fixedNullhomotopy (m d : ℕ) (hm : m < d)
    (f : C(I^ (Fin m), EuclideanSphereModel d)) (p : EuclideanSphereModel d) :
    Nonempty (FixedPointNullhomotopy f p) := by
  let f' := f.comp (cubeProjection m)
  have hc : Continuous (fun x => (f' x).val - p.val) :=
    f'.continuous.subtype_val.sub continuous_const
  obtain ⟨g, hg, hdist, hsupp⟩ := hc.exists_contDiff_approx 1
    (show Continuous (fun _ : Fin m → ℝ => (1 / 2 : ℝ)) from continuous_const)
    (fun _ => by norm_num)
  let v (x : Fin m → ℝ) := p.val + g x
  have hv (x : Fin m → ℝ) : ‖v x - (f' x).val‖ < 1 := by
    have he : v x - (f' x).val = g x - ((f' x).val - p.val) := by
      dsimp [v]
      abel
    rw [he, ← dist_eq_norm]
    exact (hdist x).trans (by norm_num)
  have hv0 (x : Fin m → ℝ) : v x ≠ 0 := by
    simpa using sphereInterpolation_ne_zero (f' x) (v x) (hv x) 1
  let V : C(I^ (Fin m), EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun x => v (cubeCoordinates x), (continuous_const.add hg.continuous).comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))⟩
  have hV (x : I^ (Fin m)) : ‖V x - (f x).val‖ < 1 := by
    have h := hv (cubeCoordinates x)
    change ‖v (cubeCoordinates x) - (f (cubeProjection m (cubeCoordinates x))).val‖ < 1 at h
    rw [cubeProjection_coordinates] at h
    exact h
  let G := continuousSphereNormalize V (fun x => by
    simpa using sphereInterpolation_ne_zero (f x) (V x) (hV x) 1)
  have hvDiff : ContDiff ℝ 1 v := contDiff_const.add hg
  let tail (x : Fin m → ℝ) := (sphereTailLinear d) (‖v x‖⁻¹ • v x)
  have htDiff : Differentiable ℝ tail := by
    have hnorm := ((hvDiff.norm ℝ hv0).inv (fun x => norm_ne_zero_iff.mpr (hv0 x))).smul hvDiff
    exact (sphereTailLinear d).differentiable.comp (hnorm.differentiable_one)
  have htSmall : dimH (Set.range tail) < (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) := by
    refine htDiff.dimH_range_le.trans_lt ?_
    have hdim : finrank ℝ (Fin m → ℝ) = m := by simp
    rw [hdim]
    simpa using (by exact_mod_cast hm : (m : ℝ≥0∞) < d)
  obtain ⟨a, ha, haTail⟩ :=
    sphere_exists_avoided_tail (by omega : 0 < d) (dense_compl_of_dimH_lt_finrank htSmall) p
  have hAvoid (x : I^ (Fin m)) : G x ≠ a := by
    intro he
    exact haTail ⟨cubeCoordinates x, congrArg sphereTail he⟩
  let K := sphereMap_fixedNullhomotopy_of_omitted d G a p ha.symm hAvoid
  refine ⟨fixedPointNullhomotopy_prepend p (sphereApproximationHomotopy f V hV) ?_ K⟩
  intro t x hx
  apply sphereApproximationHomotopy_fixed f V hV p x hx
  have hz : (f' (cubeCoordinates x)).val - p.val = 0 := by
    change (f (cubeProjection m (cubeCoordinates x))).val - p.val = 0
    rw [cubeProjection_coordinates, hx, sub_self]
  have hg0 : g (cubeCoordinates x) = 0 := by
    by_contra hn
    exact (hsupp hn) hz
  change p.val + g (cubeCoordinates x) = p.val
  rw [hg0, add_zero]

/-- Every cube map of dimension below `d` into a finite `d`-sphere
bouquet contracts while fixing the original preimage of any given point. -/
theorem cube_sphereBouquet_fixedNullhomotopy (m d : ℕ) (hm : m < d) (n : ℕ)
    (f : C(I^ (Fin m), SphereBouquet d n)) (p : SphereBouquet d n) :
    Nonempty (FixedPointNullhomotopy f p) := by
  induction n with
  | zero =>
    cases p
    have he : f = ContinuousMap.const (I^ (Fin m)) () := by
      ext x
      exact Subsingleton.elim _ _
    subst f
    exact ⟨⟨Homotopy.refl _, fun _ _ _ => rfl⟩⟩
  | succ n ih =>
    exact pointedWedge_fixedNullhomotopy_at (sphereBouquetBasepoint d n)
      (euclideanSphereBasepoint d) ih (cube_sphere_fixedNullhomotopy m d hm) f p

/-- All the cube-based homotopy groups in dimensions below `d` are trivial
at every point of a finite `d`-sphere bouquet. -/
theorem sphereBouquet_subsingleton_homotopyGroup (m d n : ℕ) (hm : m < d)
    (p : SphereBouquet d n) :
    Subsingleton (HomotopyGroup.Pi m (SphereBouquet d n) p) := by
  let c : GenLoop (Fin m) (SphereBouquet d n) p := GenLoop.const
  have hnull (f : GenLoop (Fin m) (SphereBouquet d n) p) : GenLoop.Homotopic f c := by
    obtain ⟨H⟩ := cube_sphereBouquet_fixedNullhomotopy m d hm n f.val p
    exact ⟨⟨H.homotopy, fun t x hx => (H.fixed t x (GenLoop.boundary f x hx)).trans
      (GenLoop.boundary f x hx).symm⟩⟩
  refine ⟨?_⟩
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro f g
  exact Quotient.sound ((hnull f).trans (hnull g).symm)

/-- In particular, finite `d`-sphere bouquets are simply connected. -/
theorem sphereBouquet_simplyConnected (d n : ℕ) (hd : 1 < d) :
    SimplyConnectedSpace (SphereBouquet d n) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨sphereBouquet_pathConnectedSpace d (by omega) n, ?_⟩
  intro p γ
  have hp := sphereBouquet_subsingleton_homotopyGroup 1 d n hd p
  have hfund : Subsingleton (FundamentalGroup (SphereBouquet d n) p) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (x := p)).symm.injective.subsingleton
  exact Quotient.exact (congrArg FundamentalGroup.toPath
    (hfund.allEq (FundamentalGroup.fromArrow ⟦γ⟧) (FundamentalGroup.fromArrow ⟦Path.refl p⟧)))

theorem cube_threeSphere_fixedNullhomotopy (m : ℕ) (hm : m < 3)
    (f : C(I^ (Fin m), EuclideanSphereModel 3)) (p : EuclideanSphereModel 3) :
    Nonempty (FixedPointNullhomotopy f p) := cube_sphere_fixedNullhomotopy m 3 hm f p

theorem cube_threeBouquet_fixedNullhomotopy (m : ℕ) (hm : m < 3) (n : ℕ)
    (f : C(I^ (Fin m), SphereBouquetThree n)) (p : SphereBouquetThree n) :
    Nonempty (FixedPointNullhomotopy f p) := cube_sphereBouquet_fixedNullhomotopy m 3 hm n f p

theorem sphereBouquetThree_subsingleton_homotopyGroup (m n : ℕ) (hm : m < 3)
    (p : SphereBouquetThree n) :
    Subsingleton (HomotopyGroup.Pi m (SphereBouquetThree n) p) :=
  sphereBouquet_subsingleton_homotopyGroup m 3 n hm p

theorem sphereBouquetThree_simplyConnected (n : ℕ) :
    SimplyConnectedSpace (SphereBouquetThree n) := sphereBouquet_simplyConnected 3 n (by decide)

/-- Finite bouquets of three-spheres are 2-connected. -/
theorem sphereBouquetThree_twoConnected (n : ℕ) :
    SimplyConnectedSpace (SphereBouquetThree n) ∧
      ∀ p : SphereBouquetThree n, Subsingleton (HomotopyGroup.Pi 2 (SphereBouquetThree n) p) :=
  ⟨sphereBouquetThree_simplyConnected n,
    sphereBouquetThree_subsingleton_homotopyGroup 2 n (by decide)⟩

/-- The nonempty downset's actual scale-two Rips realization is simply connected. -/
theorem scaleTwoRips_simplyConnected {α : Type*} [LinearOrder α] [Fintype α]
    {D : Set (Finset α)} (hD : DownClosed D) (hne : D.Nonempty) :
    SimplyConnectedSpace (geometricRealization (scaleTwoRipsComplex D)) := by
  obtain ⟨e⟩ := scaleTwoRips_countedSphereModel hD hne
  let : SimplyConnectedSpace (SphereBouquetThree (explicitGlobalSphereCount D)) :=
    sphereBouquetThree_simplyConnected _
  exact e.simplyConnectedSpace

end
end DaisyRips
