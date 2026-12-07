/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.SuspensionFunctor
import Mathlib.Analysis.SpecialFunctions.Sqrt

open ContinuousMap Topology

namespace DaisyRips

/-- Latitude runs from the canonical first-coordinate point to its antipode. -/
def sphereLatitudeHeight (t : unitInterval) : ℝ := 1 - 2 * (t : ℝ)

noncomputable def sphereLatitudeRadius (t : unitInterval) : ℝ :=
  Real.sqrt (1 - sphereLatitudeHeight t ^ 2)

theorem sphereLatitudeHeight_bounds (t : unitInterval) :
    -1 ≤ sphereLatitudeHeight t ∧ sphereLatitudeHeight t ≤ 1 := by
  dsimp [sphereLatitudeHeight]
  constructor <;> linarith [t.2.1, t.2.2]

theorem sphereLatitudeRadius_sq (t : unitInterval) :
    sphereLatitudeRadius t ^ 2 = 1 - sphereLatitudeHeight t ^ 2 := by
  apply Real.sq_sqrt
  have h := sphereLatitudeHeight_bounds t
  nlinarith [sq_nonneg (sphereLatitudeHeight t - 1), sq_nonneg (sphereLatitudeHeight t + 1)]

/-- Explicit normalized latitude in the actual Euclidean coordinates. -/
noncomputable def sphereLatitudeVector (d : ℕ) (t : unitInterval)
    (a : EuclideanSphereModel d) : EuclideanSpace ℝ (Fin (d + 1 + 1)) :=
  WithLp.toLp 2 (Fin.cons (sphereLatitudeHeight t)
    (fun i => sphereLatitudeRadius t * a.1 i))

theorem sphereLatitudeVector_norm (d : ℕ) (t : unitInterval) (a : EuclideanSphereModel d) :
    ‖sphereLatitudeVector d t a‖ = 1 := by
  have ha : ∑ i, (a.1 i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    have h := a.2
    simp only [Metric.mem_sphere, dist_zero_right] at h
    rw [h]
    norm_num
  have hs : ‖sphereLatitudeVector d t a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp only [sphereLatitudeVector, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ, mul_pow]
    rw [← Finset.mul_sum, ha, mul_one, sphereLatitudeRadius_sq]
    ring
  nlinarith [norm_nonneg (sphereLatitudeVector d t a)]

noncomputable def sphereLatitude (d : ℕ) :
    C(unitInterval × EuclideanSphereModel d, EuclideanSphereModel (d + 1)) := by
  refine ⟨fun z => ⟨sphereLatitudeVector d z.1 z.2, ?_⟩, ?_⟩
  · simpa only [Metric.mem_sphere, dist_zero_right] using sphereLatitudeVector_norm d z.1 z.2
  · apply Continuous.subtype_mk
    unfold sphereLatitudeVector
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1 + 1) => ℝ)).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun z : unitInterval × EuclideanSphereModel d => sphereLatitudeHeight z.1)
      unfold sphereLatitudeHeight
      fun_prop
    · change Continuous (fun z : unitInterval × EuclideanSphereModel d =>
        sphereLatitudeRadius z.1 * z.2.1 j)
      unfold sphereLatitudeRadius sphereLatitudeHeight
      fun_prop

@[simp] theorem sphereLatitude_first (d : ℕ) (t : unitInterval) (a : EuclideanSphereModel d) :
    (sphereLatitude d (t, a)).1 0 = sphereLatitudeHeight t := rfl

@[simp] theorem sphereLatitude_tail (d : ℕ) (t : unitInterval) (a : EuclideanSphereModel d)
    (i : Fin (d + 1)) :
    (sphereLatitude d (t, a)).1 i.succ = sphereLatitudeRadius t * a.1 i := rfl

@[simp] theorem sphereLatitude_zero (d : ℕ) (a : EuclideanSphereModel d) :
    sphereLatitude d (0, a) = euclideanSphereBasepoint (d + 1) := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [sphereLatitudeVector, sphereLatitude, sphereLatitudeHeight, sphereLatitudeRadius,
      euclideanSphereBasepoint, EuclideanSpace.single]

/-- The pole opposite the canonical basepoint. -/
noncomputable def euclideanSphereAntipode (d : ℕ) : EuclideanSphereModel d :=
  ⟨-(euclideanSphereBasepoint d).1, by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using
      (euclideanSphereBasepoint d).2⟩

@[simp] theorem sphereLatitude_one (d : ℕ) (a : EuclideanSphereModel d) :
    sphereLatitude d (1, a) = euclideanSphereAntipode (d + 1) := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [sphereLatitudeVector, sphereLatitude, sphereLatitudeHeight, sphereLatitudeRadius,
      euclideanSphereAntipode, euclideanSphereBasepoint, EuclideanSpace.single] <;> norm_num

/-- The concrete latitude homotopy has both endpoints independent of its input. -/
noncomputable def sphereLatitudeHomotopy (d : ℕ) :
    Homotopy (ContinuousMap.const (EuclideanSphereModel d) (euclideanSphereBasepoint (d + 1)))
      (ContinuousMap.const _ (euclideanSphereAntipode (d + 1))) :=
  ⟨sphereLatitude d, sphereLatitude_zero d, sphereLatitude_one d⟩

/-- A genuine continuous map from the standard unreduced suspension to the next
Euclidean sphere; no suspension/sphere identification is assumed. -/
noncomputable def sphereSuspensionComparison (d : ℕ) :
    C(ConeSuspension (EuclideanSphereModel d), EuclideanSphereModel (d + 1)) :=
  attachmentPushoutMap (ContinuousMap.const (EuclideanSphereModel d) ()) intervalConeBase
    (ContinuousMap.const Unit (euclideanSphereBasepoint (d + 1)))
    (intervalConeDesc _ _ (sphereLatitudeHomotopy d)) (by
      apply ContinuousMap.ext
      intro a
      exact (sphereLatitude_zero d a).symm)

@[simp] theorem sphereSuspensionComparison_south (d : ℕ) :
    sphereSuspensionComparison d (coneSuspensionSouth (EuclideanSphereModel d)) =
      euclideanSphereBasepoint (d + 1) := rfl

@[simp] theorem sphereSuspensionComparison_north (d : ℕ) :
    sphereSuspensionComparison d (coneSuspensionNorth (EuclideanSphereModel d)) =
      euclideanSphereAntipode (d + 1) := rfl

theorem suspensionCylinder_surjective {A : Type*} [TopologicalSpace A] [Nonempty A] :
    Function.Surjective (suspensionCylinder (A := A)) := by
  intro q
  refine Quot.inductionOn q ?_
  intro z
  cases z with
  | inl u =>
    cases u
    exact ⟨(0, Classical.choice ‹Nonempty A›), suspensionCylinder_zero _⟩
  | inr q =>
    refine Quot.inductionOn q ?_
    intro z
    cases z with
    | inl z => exact ⟨z, rfl⟩
    | inr u =>
      cases u
      exact ⟨(1, Classical.choice ‹Nonempty A›), suspensionCylinder_one _⟩

@[simp] theorem sphereSuspensionComparison_cylinder (d : ℕ) (t : unitInterval)
    (a : EuclideanSphereModel d) :
    sphereSuspensionComparison d (suspensionCylinder (t, a)) = sphereLatitude d (t, a) := rfl

/-- Away from either pole the latitude radius is strictly positive. -/
theorem sphereLatitudeRadius_pos (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    0 < sphereLatitudeRadius t := by
  apply Real.sqrt_pos.mpr
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (by
    intro h; exact h0 (Subtype.ext h.symm))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (by
    intro h; exact h1 (Subtype.ext h))
  dsimp [sphereLatitudeHeight]
  nlinarith [mul_pos ht0 (sub_pos.mpr ht1)]

/-- The only lost cylinder coordinates are precisely those at its two ends. -/
theorem sphereLatitude_fibers (d : ℕ) (t s : unitInterval)
    (a b : EuclideanSphereModel d) (h : sphereLatitude d (t, a) = sphereLatitude d (s, b)) :
    suspensionCylinder (t, a) = suspensionCylinder (s, b) := by
  have ht : t = s := by
    apply Subtype.ext
    have hh := congrArg (fun y : EuclideanSphereModel (d + 1) => y.1 0) h
    change sphereLatitudeHeight t = sphereLatitudeHeight s at hh
    dsimp [sphereLatitudeHeight] at hh
    linarith
  subst s
  by_cases h0 : t = 0
  · subst t; simp
  by_cases h1 : t = 1
  · subst t; simp
  have hr := ne_of_gt (sphereLatitudeRadius_pos t h0 h1)
  have hab : a = b := by
    apply Subtype.ext
    ext i
    have hh := congrArg (fun y : EuclideanSphereModel (d + 1) => y.1 i.succ) h
    exact mul_left_cancel₀ hr hh
  rw [hab]

theorem sphereSuspensionComparison_injective (d : ℕ) :
    Function.Injective (sphereSuspensionComparison d) := by
  let : Nonempty (EuclideanSphereModel d) := ⟨euclideanSphereBasepoint d⟩
  intro x y h
  obtain ⟨⟨t,a⟩, rfl⟩ := suspensionCylinder_surjective x
  obtain ⟨⟨s,b⟩, rfl⟩ := suspensionCylinder_surjective y
  exact sphereLatitude_fibers d t s a b h

/-- The remaining coordinates have the exact nonnegative squared mass needed
for normalization, including at both poles. -/
theorem euclideanSphere_tail_sq (d : ℕ) (y : EuclideanSphereModel (d + 1)) :
    ∑ i : Fin (d + 1), (y.1 i.succ) ^ 2 = 1 - (y.1 0) ^ 2 := by
  have h : ‖y.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using y.2
  have hh := EuclideanSpace.real_norm_sq_eq y.1
  rw [h, Fin.sum_univ_succ] at hh
  linarith

theorem euclideanSphere_first_bounds (d : ℕ) (y : EuclideanSphereModel (d + 1)) :
    -1 ≤ y.1 0 ∧ y.1 0 ≤ 1 := by
  have h := euclideanSphere_tail_sq d y
  have hn : 0 ≤ ∑ i : Fin (d + 1), (y.1 i.succ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  constructor <;> nlinarith [sq_nonneg (y.1 0 + 1), sq_nonneg (y.1 0 - 1)]

noncomputable def spherePointHeight (d : ℕ) (y : EuclideanSphereModel (d + 1)) : unitInterval :=
  ⟨(1 - y.1 0) / 2, by
    have h := euclideanSphere_first_bounds d y
    constructor <;> linarith⟩

@[simp] theorem spherePointHeight_latitude (d : ℕ) (y : EuclideanSphereModel (d + 1)) :
    sphereLatitudeHeight (spherePointHeight d y) = y.1 0 := by
  dsimp [spherePointHeight, sphereLatitudeHeight]
  ring

/-- Normalize the tail whenever it has positive radius. No continuity of this
partial inverse is asserted or needed for compact-to-Hausdorff descent. -/
noncomputable def spherePointNormalize (d : ℕ) (y : EuclideanSphereModel (d + 1))
    (hr : sphereLatitudeRadius (spherePointHeight d y) ≠ 0) : EuclideanSphereModel d := by
  let r := sphereLatitudeRadius (spherePointHeight d y)
  let a : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun i => y.1 i.succ / r)
  refine ⟨a, ?_⟩
  have hs : ‖a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [a, div_pow]
    rw [← Finset.sum_div, euclideanSphere_tail_sq]
    have hh : r ^ 2 = 1 - (y.1 0) ^ 2 := by
      dsimp [r]
      rw [sphereLatitudeRadius_sq, spherePointHeight_latitude]
    rw [← hh, div_self (pow_ne_zero 2 hr)]
  have hn : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
  simpa only [Metric.mem_sphere, dist_zero_right] using hn

@[simp] theorem spherePointNormalize_apply (d : ℕ) (y : EuclideanSphereModel (d + 1))
    (hr : sphereLatitudeRadius (spherePointHeight d y) ≠ 0) (i : Fin (d + 1)) :
    (spherePointNormalize d y hr).1 i =
      y.1 i.succ / sphereLatitudeRadius (spherePointHeight d y) := rfl

/-- Every point of the next sphere is a latitude point; the zero-radius case
is handled by zero tail coordinates rather than division by zero. -/
theorem sphereLatitude_surjective (d : ℕ) : Function.Surjective (sphereLatitude d) := by
  intro y
  let t := spherePointHeight d y
  by_cases hr : sphereLatitudeRadius t = 0
  · refine ⟨(t, euclideanSphereBasepoint d), ?_⟩
    have hz : ∑ i : Fin (d + 1), (y.1 i.succ) ^ 2 = 0 := by
      rw [euclideanSphere_tail_sq]
      have h := sphereLatitudeRadius_sq t
      rw [hr] at h
      simpa only [t, spherePointHeight_latitude, zero_pow (by decide : 2 ≠ 0)] using h.symm
    have ht : ∀ i : Fin (d + 1), y.1 i.succ = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y.1 i.succ))).mp hz
      intro i
      exact sq_eq_zero_iff.mp (hh i (Finset.mem_univ i))
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact spherePointHeight_latitude d y
    · change sphereLatitudeRadius t * _ = y.1 j.succ
      rw [hr, zero_mul, ht]
  · refine ⟨(t, spherePointNormalize d y hr), ?_⟩
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact spherePointHeight_latitude d y
    · change sphereLatitudeRadius t * (y.1 j.succ / sphereLatitudeRadius t) = y.1 j.succ
      exact mul_div_cancel₀ _ hr

theorem sphereSuspensionComparison_surjective (d : ℕ) :
    Function.Surjective (sphereSuspensionComparison d) := by
  intro y
  obtain ⟨⟨t,a⟩, hy⟩ := sphereLatitude_surjective d y
  exact ⟨suspensionCylinder (t,a), hy⟩

/-- The actual standard unreduced suspension of the Euclidean d-sphere is
homeomorphic to the Euclidean (d+1)-sphere. -/
noncomputable def euclideanSphereSuspensionHomeomorph (d : ℕ) :
    ConeSuspension (EuclideanSphereModel d) ≃ₜ EuclideanSphereModel (d + 1) :=
  (Equiv.ofBijective (sphereSuspensionComparison d)
    ⟨sphereSuspensionComparison_injective d, sphereSuspensionComparison_surjective d⟩).toHomeomorphOfContinuousClosed (sphereSuspensionComparison d).continuous
      (sphereSuspensionComparison d).continuous.isClosedMap

@[simp] theorem euclideanSphereSuspensionHomeomorph_south (d : ℕ) :
    euclideanSphereSuspensionHomeomorph d (coneSuspensionSouth (EuclideanSphereModel d)) =
      euclideanSphereBasepoint (d + 1) := rfl

@[simp] theorem euclideanSphereSuspensionHomeomorph_north (d : ℕ) :
    euclideanSphereSuspensionHomeomorph d (coneSuspensionNorth (EuclideanSphereModel d)) =
      euclideanSphereAntipode (d + 1) := rfl

/-- The requested positive-copy comparison at one sphere, for the actual
canonical bouquet models rather than an abstract replacement family. -/
noncomputable def sphereBouquetOneSuspensionHomeomorph (d : ℕ) :
    ConeSuspension (SphereBouquet d 1) ≃ₜ SphereBouquet (d + 1) 1 :=
  (coneSuspensionHomeomorphCongr (sphereBouquetOneHomeomorph d)).trans
    ((euclideanSphereSuspensionHomeomorph d).trans (sphereBouquetOneHomeomorph (d + 1)).symm)

@[simp] theorem sphereBouquetOneSuspensionHomeomorph_south (d : ℕ) :
    sphereBouquetOneSuspensionHomeomorph d (coneSuspensionSouth (SphereBouquet d 1)) =
      sphereBouquetBasepoint (d + 1) 1 := by
  apply (sphereBouquetOneHomeomorph (d + 1)).injective
  simp [sphereBouquetOneSuspensionHomeomorph]

noncomputable def sphereBouquetTwoOneSuspensionToThreeOne :
    ConeSuspension (SphereBouquetTwo 1) ≃ₜ SphereBouquetThree 1 :=
  sphereBouquetOneSuspensionHomeomorph 2

/-- A one-copy unbased model of the link already suffices to transfer its
suspension to the concrete next-dimensional bouquet. Suspension supplies
canonical poles, so this transfer preserves the south pole automatically. -/
noncomputable def sphereBouquetOneSuspensionModelEquiv (d : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquet d 1) :
    ConeSuspension A ≃ₕ SphereBouquet (d + 1) 1 :=
  (coneSuspensionHomotopyEquiv e).trans (sphereBouquetOneSuspensionHomeomorph d).toHomotopyEquiv

@[simp] theorem sphereBouquetOneSuspensionModelEquiv_south (d : ℕ)
    {A : Type*} [TopologicalSpace A] (e : A ≃ₕ SphereBouquet d 1) :
    sphereBouquetOneSuspensionModelEquiv d e (coneSuspensionSouth A) =
      sphereBouquetBasepoint (d + 1) 1 := by
  change sphereBouquetOneSuspensionHomeomorph d (coneSuspensionSouth (SphereBouquet d 1)) = _
  exact sphereBouquetOneSuspensionHomeomorph_south d

/-- One-copy suspension comparison packaged with its chosen point. -/
noncomputable def sphereBouquetOneSuspensionBasedHomeomorph (d : ℕ) :
    BasedHomeomorph (coneSuspensionSouth (SphereBouquet d 1)) (sphereBouquetBasepoint (d + 1) 1) :=
  ⟨sphereBouquetOneSuspensionHomeomorph d, sphereBouquetOneSuspensionHomeomorph_south d⟩

@[simp] theorem sphereBouquetOneSuspensionHomeomorph_north (d : ℕ) :
    sphereBouquetOneHomeomorph (d + 1)
      (sphereBouquetOneSuspensionHomeomorph d (coneSuspensionNorth (SphereBouquet d 1))) =
      euclideanSphereAntipode (d + 1) := by
  simp [sphereBouquetOneSuspensionHomeomorph]

end DaisyRips
