/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc
import Mathlib.GroupTheory.Perm.Fin

open scoped unitInterval Topology.Homotopy BigOperators

namespace DaisyRips

variable {N X : Type*} [TopologicalSpace X] {x : X}

noncomputable section

/-- A cube with stationary upper sides and stationary intersections of distinct
lower sides. Time is the first factor. -/
structure CubicalBoundaryMap (N X : Type*) [TopologicalSpace X] (x : X) where
  map : C(I × (N → I), X)
  ends (t : I) (ht : t = 0 ∨ t = 1) (z : N → I) (hz : z ∈ Cube.boundary N) :
    map (t, z) = x
  upper (t : I) (z : N → I) (i : N) (hi : z i = 1) : map (t, z) = x
  corner (t : I) (z : N → I) (i j : N) (hij : i ≠ j) (hi : z i = 0) (hj : z j = 0) :
    map (t, z) = x

namespace CubicalBoundaryMap

variable [DecidableEq N]

/-- The spatial cube at an endpoint of time. -/
def endpoint (H : CubicalBoundaryMap N X x) (t : I) (ht : t = 0 ∨ t = 1) : GenLoop N X x :=
  ⟨H.map.comp ⟨fun z => (t, z), by fun_prop⟩, H.ends t ht⟩

/-- The lower side, with time in the coordinate formerly fixed to zero. -/
def side (H : CubicalBoundaryMap N X x) (i : N) : GenLoop N X x :=
  ⟨H.map.comp ⟨fun z => (z i, Function.update z i 0), by
    exact (continuous_apply i).prodMk ((continuous_update i).comp
      (continuous_id.prodMk continuous_const))⟩, by
    intro z hz
    obtain ⟨j, hj | hj⟩ := hz
    · by_cases h : j = i
      · subst j
        exact H.ends _ (Or.inl hj) _ ⟨i, Or.inl (Function.update_self i 0 z)⟩
      · exact H.corner _ _ i j (Ne.symm h) (Function.update_self i 0 z)
          ((Function.update_of_ne h _ _).trans hj)
    · by_cases h : j = i
      · subst j
        exact H.ends _ (Or.inr hj) _ ⟨i, Or.inl (Function.update_self i 0 z)⟩
      · exact H.upper _ _ j ((Function.update_of_ne h _ _).trans hj)⟩

private abbrev clip (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

private theorem clip_zero : clip 0 = 0 := Set.projIcc_left (zero_le_one : (0 : ℝ) ≤ 1)

private theorem clip_one : clip 1 = 1 := Set.projIcc_right (zero_le_one : (0 : ℝ) ≤ 1)

private theorem clip_coe (t : I) : clip (t : ℝ) = t := Set.projIcc_val _ t

private def collar (H : CubicalBoundaryMap N X x) (i : N) : C(I × (N → I), X) where
  toFun p :=
    if (p.2 i : ℝ) ≤ 1 / 2 then
      H.map (clip (2 * p.2 i * p.1), Function.update p.2 i 0)
    else
      H.map (p.1, Function.update p.2 i (clip (2 * p.2 i - 1)))
  continuous_toFun := by
    apply continuous_if_le (f := fun p : I × (N → I) => (p.2 i : ℝ))
      (g := fun _ => (1 / 2 : ℝ)) (by fun_prop) continuous_const
    · apply Continuous.continuousOn
      apply H.map.continuous.comp
      apply Continuous.prodMk
      · exact (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp (by fun_prop)
      · exact (continuous_update i).comp (continuous_snd.prodMk continuous_const)
    · apply Continuous.continuousOn
      apply H.map.continuous.comp
      apply continuous_fst.prodMk
      exact (continuous_update i).comp (continuous_snd.prodMk ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp (by fun_prop)))
    · intro p hp
      rw [hp, show (2 : ℝ) * (1 / 2) * p.1 = p.1 by ring,
        show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, clip_zero, clip_coe]

private theorem collar_apply (H : CubicalBoundaryMap N X x) (i : N) (t : I) (z : N → I) :
    H.collar i (t, z) =
      if (z i : ℝ) ≤ 1 / 2 then H.map (clip (2 * z i * t), Function.update z i 0)
      else H.map (t, Function.update z i (clip (2 * z i - 1))) := rfl

private theorem collar_zero_side (H : CubicalBoundaryMap N X x) (i : N) (t : I) (z : N → I)
    (hi : z i = 0) : H.collar i (t, z) = x := by
  rw [collar_apply]
  simpa only [hi, Set.Icc.coe_zero, mul_zero, zero_mul,
    ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), clip_zero] using
    H.ends 0 (Or.inl rfl) (Function.update z i 0) ⟨i, Or.inl (Function.update_self i 0 z)⟩

private theorem collar_other_zero_side (H : CubicalBoundaryMap N X x) {i j : N} (hji : j ≠ i)
    (h : ∀ t (z : N → I), z j = 0 → H.map (t, z) = x) (t : I) (z : N → I) (hj : z j = 0) :
    H.collar i (t, z) = x := by
  rw [collar_apply]
  split_ifs
  · exact h _ _ ((Function.update_of_ne hji _ _).trans hj)
  · exact h _ _ ((Function.update_of_ne hji _ _).trans hj)

private theorem collar_upper (H : CubicalBoundaryMap N X x) (i : N) (t : I) (z : N → I)
    (j : N) (hj : z j = 1) : H.collar i (t, z) = x := by
  rw [collar_apply]
  by_cases h : j = i
  · subst j
    rw [hj, Set.Icc.coe_one, ite_eq_right (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      clip_one]
    exact H.upper _ _ i (Function.update_self i 1 z)
  · split_ifs <;> exact H.upper _ _ j ((Function.update_of_ne h _ _).trans hj)

private theorem collar_zero (H : CubicalBoundaryMap N X x) (i : N) (z : N → I) :
    H.collar i (0, z) = GenLoop.transAt i GenLoop.const (H.endpoint 0 (Or.inl rfl)) z := by
  rw [collar_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs
  · rw [Set.Icc.coe_zero, mul_zero, clip_zero]
    exact H.ends _ (Or.inl rfl) _ ⟨i, Or.inl (Function.update_self i 0 z)⟩
  · rfl

private theorem collar_one (H : CubicalBoundaryMap N X x) (i : N) (z : N → I) :
    H.collar i (1, z) = GenLoop.transAt i (H.side i) (H.endpoint 1 (Or.inr rfl)) z := by
  rw [collar_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs
  · simp only [Set.Icc.coe_one, mul_one]
    change H.map _ = H.map ((Function.update z i (clip (2 * z i))) i,
      Function.update (Function.update z i (clip (2 * z i))) i 0)
    rw [Function.update_self, Function.update_idem]
  · rfl

private def erase (H : CubicalBoundaryMap N X x) (i : N) : CubicalBoundaryMap N X x where
  map := H.collar i
  ends t ht z hz := by
    rcases ht with rfl | rfl
    · exact (H.collar_zero i z).trans (GenLoop.boundary _ _ hz)
    · exact (H.collar_one i z).trans (GenLoop.boundary _ _ hz)
  upper := H.collar_upper i
  corner t z j k hjk hj hk := by
    by_cases hji : j = i
    · subst j
      exact H.collar_zero_side i t z hj
    by_cases hki : k = i
    · subst k
      exact H.collar_zero_side i t z hk
    rw [collar_apply]
    split_ifs <;> exact H.corner _ _ j k hjk ((Function.update_of_ne hji _ _).trans hj)
      ((Function.update_of_ne hki _ _).trans hk)

private theorem erase_side (H : CubicalBoundaryMap N X x) {i j : N} (hji : j ≠ i) :
    (H.erase i).side j = GenLoop.transAt i GenLoop.const (H.side j) := by
  ext z
  change H.collar i (z j, Function.update z j 0) = _
  rw [collar_apply, GenLoop.transAt, GenLoop.coe_copy, Function.update_of_ne hji.symm]
  split_ifs
  · exact H.corner _ _ i j hji.symm (Function.update_self i 0 _)
      ((Function.update_of_ne hji _ _).trans (Function.update_self j 0 z))
  · change H.map _ = H.map ((Function.update z i (clip (2 * z i - 1))) j,
      Function.update (Function.update z i (clip (2 * z i - 1))) j 0)
    rw [Function.update_of_ne hji, Function.update_comm hji]

/-- The class of a generalized loop in additive notation. -/
def loopClass (f : GenLoop N X x) : Additive (HomotopyGroup N X x) :=
  Additive.ofMul (⟦f⟧ : HomotopyGroup N X x)

variable [Nontrivial N]

private theorem loopClass_transAt (i : N) (f g : GenLoop N X x) :
    loopClass (GenLoop.transAt i f g) = loopClass f + loopClass g := by
  apply congrArg Additive.ofMul
  let F : HomotopyGroup N X x := ⟦f⟧
  let G : HomotopyGroup N X x := ⟦g⟧
  change (⟦GenLoop.transAt i f g⟧ : HomotopyGroup N X x) = F * G
  exact (HomotopyGroup.mul_spec (i := i) (p := g) (q := f)).symm.trans (mul_comm G F)

private theorem loopClass_const : loopClass (GenLoop.const : GenLoop N X x) = 0 :=
  congrArg Additive.ofMul HomotopyGroup.one_def.symm

private theorem class_shift (H : CubicalBoundaryMap N X x) (s : Finset N)
    (hs : ∀ i ∉ s, ∀ t (z : N → I), z i = 0 → H.map (t, z) = x) :
    loopClass (H.endpoint 0 (Or.inl rfl)) =
      loopClass (H.endpoint 1 (Or.inr rfl)) + ∑ i ∈ s, loopClass (H.side i) := by
  induction s using Finset.induction_on generalizing H with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    apply congrArg Additive.ofMul
    apply Quotient.sound
    exact ⟨{
      toContinuousMap := H.map
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun t z hz => by
        obtain ⟨i, hi | hi⟩ := hz
        · exact (hs i (Finset.notMem_empty _) t z hi).trans (H.ends 0 (Or.inl rfl) _
            ⟨i, Or.inl hi⟩).symm
        · exact (H.upper t z i hi).trans (H.ends 0 (Or.inl rfl) _ ⟨i, Or.inr hi⟩).symm }⟩
  | @insert i s hi ih =>
    have he := ih (H.erase i) (by
      intro j hj t z hz
      by_cases hji : j = i
      · subst j
        exact H.collar_zero_side i t z hz
      · exact H.collar_other_zero_side hji
          (hs j (by simp [hji, hj])) t z hz)
    have h₀ : (H.erase i).endpoint 0 (Or.inl rfl) =
        GenLoop.transAt i GenLoop.const (H.endpoint 0 (Or.inl rfl)) := GenLoop.ext _ _ (H.collar_zero i)
    have h₁ : (H.erase i).endpoint 1 (Or.inr rfl) =
        GenLoop.transAt i (H.side i) (H.endpoint 1 (Or.inr rfl)) := GenLoop.ext _ _ (H.collar_one i)
    rw [h₀, h₁, loopClass_transAt, loopClass_transAt, loopClass_const, zero_add] at he
    have hsides : (∑ j ∈ s, loopClass ((H.erase i).side j)) =
        ∑ j ∈ s, loopClass (H.side j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [H.erase_side (by rintro rfl; exact hi hj), loopClass_transAt, loopClass_const, zero_add]
    rw [he, hsides, Finset.sum_insert hi]
    ac_rfl

/-- The bottom class equals the top class plus the lower-side classes. -/
theorem boundary_sum [Fintype N] (H : CubicalBoundaryMap N X x) :
    loopClass (H.endpoint 0 (Or.inl rfl)) =
      loopClass (H.endpoint 1 (Or.inr rfl)) + ∑ i, loopClass (H.side i) :=
  H.class_shift Finset.univ (fun i hi => (hi (Finset.mem_univ i)).elim)


private abbrev center (t : I) : ℝ := 2 * t - 1

private def rotationDen (t : I) : ℝ := (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2

private theorem rotationDen_pos (t : I) : 0 < rotationDen t := by
  dsimp [rotationDen]
  nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]

private def rotateFirst (t a b : I) : ℝ :=
  ((1 - (t : ℝ)) * center a - (t : ℝ) * center b) / rotationDen t

private def rotateSecond (t a b : I) : ℝ :=
  ((t : ℝ) * center a + (1 - (t : ℝ)) * center b) / rotationDen t

private theorem rotateFirst_inv (t a b : I) :
    (1 - (t : ℝ)) * rotateFirst t a b + (t : ℝ) * rotateSecond t a b = center a := by
  unfold rotateFirst rotateSecond
  field_simp [ne_of_gt (rotationDen_pos t)]
  unfold rotationDen
  ring

private theorem rotateSecond_inv (t a b : I) :
    - (t : ℝ) * rotateFirst t a b + (1 - (t : ℝ)) * rotateSecond t a b = center b := by
  unfold rotateFirst rotateSecond
  field_simp [ne_of_gt (rotationDen_pos t)]
  unfold rotationDen
  ring

private theorem abs_lt_one_of_clip_interior {r : ℝ}
    (h₀ : clip ((r + 1) / 2) ≠ 0) (h₁ : clip ((r + 1) / 2) ≠ 1) : |r| < 1 := by
  apply abs_lt.mpr
  constructor
  · by_contra! h
    exact h₀ (Set.projIcc_of_le_left _ (by linarith))
  · by_contra! h
    exact h₁ (Set.projIcc_of_right_le _ (by linarith))

private theorem abs_lt_one_center_combo (t : I) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    |(1 - (t : ℝ)) * a + (t : ℝ) * b| < 1 := by
  have ht := t.prop
  have h₀ : 0 ≤ (t : ℝ) := ht.1
  have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht.2
  have hmax : max |a| |b| < 1 := max_lt ha hb
  calc
    _ ≤ |(1 - (t : ℝ)) * a| + |(t : ℝ) * b| := abs_add_le _ _
    _ = (1 - (t : ℝ)) * |a| + (t : ℝ) * |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₀]
    _ ≤ (1 - (t : ℝ)) * max |a| |b| + (t : ℝ) * max |a| |b| := by
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h₀)
    _ = max |a| |b| := by ring
    _ < 1 := hmax

private def rotateCoords (i j : N) (t : I) (z : N → I) (k : N) : I :=
  if k = i then clip ((rotateFirst t (z i) (z j) + 1) / 2)
  else if k = j then clip ((rotateSecond t (z i) (z j) + 1) / 2)
  else z k

omit [Nontrivial N] in
private theorem continuous_rotateCoords (i j : N) :
    Continuous (fun p : I × (N → I) => rotateCoords i j p.1 p.2) := by
  have hc : Continuous (clip : ℝ → I) := continuous_projIcc
  have ht : Continuous (fun p : I × (N → I) => rotationDen p.1) := by
    unfold rotationDen
    fun_prop
  apply continuous_pi
  intro k
  by_cases hi : k = i
  · simp only [rotateCoords, hi, ite_true]
    apply hc.comp
    unfold rotateFirst
    apply Continuous.div_const
    apply Continuous.add_const
    apply Continuous.div (by fun_prop) ht fun p => ne_of_gt (rotationDen_pos p.1)
  · by_cases hj : k = j
    · subst k
      simp only [rotateCoords, hi, ite_true, ite_false]
      apply hc.comp
      unfold rotateSecond
      apply Continuous.div_const
      apply Continuous.add_const
      apply Continuous.div (by fun_prop) ht fun p => ne_of_gt (rotationDen_pos p.1)
    · simp only [rotateCoords, hi, hj, ite_false]
      exact (continuous_apply k).comp continuous_snd

omit [Nontrivial N] in
private theorem rotateCoords_boundary {i j : N} (hij : i ≠ j) (t : I) (z : N → I)
    (hz : z ∈ Cube.boundary N) : rotateCoords i j t z ∈ Cube.boundary N := by
  by_contra h
  have h₀ k : rotateCoords i j t z k ≠ 0 := fun hk => h ⟨k, Or.inl hk⟩
  have h₁ k : rotateCoords i j t z k ≠ 1 := fun hk => h ⟨k, Or.inr hk⟩
  have ha : |rotateFirst t (z i) (z j)| < 1 := abs_lt_one_of_clip_interior
    (by simpa only [rotateCoords, ite_true] using h₀ i)
    (by simpa only [rotateCoords, ite_true] using h₁ i)
  have hb : |rotateSecond t (z i) (z j)| < 1 := abs_lt_one_of_clip_interior
    (by simpa only [rotateCoords, Ne.symm hij, ite_false, ite_true] using h₀ j)
    (by simpa only [rotateCoords, Ne.symm hij, ite_false, ite_true] using h₁ j)
  obtain ⟨k, hk⟩ := hz
  obtain rfl | hki := eq_or_ne k i
  · have hi := abs_lt_one_center_combo t ha hb
    rw [rotateFirst_inv] at hi
    rcases hk with hki | hki
    · rw [hki] at hi
      change |2 * (0 : ℝ) - 1| < 1 at hi
      norm_num at hi
    · rw [hki] at hi
      change |2 * (1 : ℝ) - 1| < 1 at hi
      norm_num at hi
  · obtain rfl | hkj := eq_or_ne k j
    · have hneg : |-rotateFirst t (z i) (z k)| < 1 := by rwa [abs_neg]
      have hj := abs_lt_one_center_combo t hb hneg
      rw [show (1 - (t : ℝ)) * rotateSecond t (z i) (z k) +
        (t : ℝ) * -rotateFirst t (z i) (z k) =
          -(t : ℝ) * rotateFirst t (z i) (z k) +
            (1 - (t : ℝ)) * rotateSecond t (z i) (z k) by ring, rotateSecond_inv] at hj
      rcases hk with hkj | hkj
      · rw [hkj] at hj
        change |2 * (0 : ℝ) - 1| < 1 at hj
        norm_num at hj
      · rw [hkj] at hj
        change |2 * (1 : ℝ) - 1| < 1 at hj
        norm_num at hj
    · exact h ⟨k, by simpa only [rotateCoords, hki, hkj, ite_false] using hk⟩

omit [Nontrivial N] in
private theorem rotateCoords_zero (i j : N) (z : N → I) : rotateCoords i j 0 z = z := by
  funext k
  simp only [rotateCoords, rotateFirst, rotateSecond, rotationDen, Set.Icc.coe_zero]
  split_ifs with hi hj <;> try rfl
  · subst k
    exact (congrArg clip (by ring : _ = ((z i) : ℝ))).trans (clip_coe (z i))
  · subst k
    exact (congrArg clip (by ring : _ = ((z j) : ℝ))).trans (clip_coe (z j))

omit [Nontrivial N] in
private theorem rotateCoords_one (i j : N) (z : N → I) :
    rotateCoords i j 1 z =
      fun k => if k = i then unitInterval.symm (z j) else z (Equiv.swap i j k) := by
  funext k
  simp only [rotateCoords, rotateFirst, rotateSecond, rotationDen, Set.Icc.coe_one]
  split_ifs with hi hj
  · subst k
    apply (congrArg clip (show _ = (unitInterval.symm (z j) : ℝ) from ?_)).trans
      (clip_coe (unitInterval.symm (z j)))
    rw [unitInterval.coe_symm_eq]
    ring
  · subst k
    rw [Equiv.swap_apply_right]
    exact (congrArg clip (by ring : _ = ((z i) : ℝ))).trans (clip_coe (z i))
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem loopClass_swap (f : GenLoop N X x) {i j : N} (hij : i ≠ j) :
    loopClass (GenLoop.congr x (Equiv.swap i j) f) = -loopClass f := by
  let g := GenLoop.congr x (Equiv.swap i j) f
  have hfg : GenLoop.Homotopic f (GenLoop.symmAt j g) := by
    exact ⟨{
      toContinuousMap := ⟨fun p => f (rotateCoords i j p.1 p.2),
        f.val.continuous.comp (continuous_rotateCoords i j)⟩
      map_zero_left := fun z => congrArg f (rotateCoords_zero i j z)
      map_one_left := fun z => by
        change f (rotateCoords i j 1 z) =
          f (fun k => if Equiv.swap i j k = j then unitInterval.symm (z j) else z (Equiv.swap i j k))
        rw [rotateCoords_one i j]
        congr 1
        funext k
        have h : Equiv.swap i j k = j ↔ k = i := by
          exact ⟨fun he => (Equiv.swap i j).injective (he.trans (Equiv.swap_apply_left i j).symm),
            fun he => he ▸ Equiv.swap_apply_left i j⟩
        simp only [h]
      prop' := fun t z hz =>
        (GenLoop.boundary f _ (rotateCoords_boundary hij t z hz)).trans (GenLoop.boundary f _ hz).symm }⟩
  have h := congrArg (Additive.ofMul : HomotopyGroup N X x → _) (Quotient.sound hfg)
  have hinv : loopClass (GenLoop.symmAt j g) = -loopClass g :=
    congrArg Additive.ofMul (HomotopyGroup.inv_spec (i := j) (p := g)).symm
  change loopClass f = loopClass (GenLoop.symmAt j g) at h
  rw [hinv] at h
  rw [h, neg_neg]

/-- Reindexing a cubical loop acts on its homotopy class by the sign of the permutation. -/
theorem loopClass_perm [Fintype N] (f : GenLoop N X x) (p : Equiv.Perm N) :
    loopClass (GenLoop.congr x p f) = (Equiv.Perm.sign p : ℤ) • loopClass f := by
  induction p using Equiv.Perm.swap_induction_on generalizing f with
  | one =>
    have h : GenLoop.congr x (1 : Equiv.Perm N) f = f := GenLoop.ext _ _ fun _ => rfl
    simp [h]
  | swap_mul p i j hij ih =>
    have h : GenLoop.congr x (Equiv.swap i j * p) f =
        GenLoop.congr x (Equiv.swap i j) (GenLoop.congr x p f) := GenLoop.ext _ _ fun _ => rfl
    rw [h, loopClass_swap _ hij, ih, map_mul, Equiv.Perm.sign_swap hij]
    simp

end CubicalBoundaryMap

end

end DaisyRips
