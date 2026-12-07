/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Nodup

/-! Recursive domains for weighted point counts. -/

namespace DaisyRips.CorankThreeCapTen

/-- A fixed-count cell has tail weight zero. A tail cell has freely
varying smaller counts and a count at its tail weight of `shift + v`. -/
structure Chamber where
  tailWeight : ℕ
  shift : ℕ
  offset : ℕ
  fixedCounts : List (ℕ × ℕ)
  deriving DecidableEq

/-- Weighted mass of classes of sizes 2 through the indicated size. -/
def smallerMass (counts : ℕ → ℕ) : ℕ → ℕ
  | 0 | 1 => 0
  | w + 2 => smallerMass counts (w + 1) + (w + 2) * counts (w + 2)

def Chamber.count (C : Chamber) (x : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w < C.tailWeight then x w
  else if w = C.tailWeight then C.shift + x 1
  else (C.fixedCounts.lookup w).getD 0

/-- In a tail cell the first free variable is the singleton count. -/
def Chamber.singletons (C : Chamber) (x : ℕ → ℕ) : ℕ :=
  if C.tailWeight = 0 then x 0 + C.offset else x 0

/-- In a fixed-count cell the first free variable is girth minus four. -/
def Chamber.girthOffset (C : Chamber) (x : ℕ → ℕ) : ℕ :=
  if C.tailWeight = 0 then x 0 else
    x 0 + smallerMass x (C.tailWeight - 1) + C.tailWeight * x 1 + C.offset

private def ceiling (r w : ℕ) : ℕ := (r + w - 1) / w

private theorem ceiling_spec (r w : ℕ) (hr : 0 < r) (hw : 0 < w) :
    r ≤ w * ceiling r w ∧ ∀ j, j < ceiling r w → w * j < r := by
  let k := ceiling r w
  change r ≤ w * k ∧ ∀ j, j < k → w * j < r
  have hk : k * w ≤ r + w - 1 := Nat.div_mul_le_self _ _
  have hk' : r + w - 1 < (k + 1) * w := by
    exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self k)
  constructor
  · rw [Nat.add_mul, Nat.one_mul] at hk'
    rw [Nat.mul_comm]
    omega
  · intro j hj
    have hh := Nat.mul_le_mul_right w (show j + 1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    rw [Nat.mul_comm]
    omega

private def Chamber.pin (C : Chamber) (w j : ℕ) : Chamber :=
  { C with fixedCounts := (w, j) :: C.fixedCounts }

private def fixedCell (d r : ℕ) : Chamber := ⟨0, 0, r - 2 * d, [(2, d)]⟩

private def tailCell (w r : ℕ) : Chamber :=
  ⟨w, ceiling r w, w * ceiling r w - r, []⟩

/-- Take the bounded counts in increasing order and then the tail. -/
def chambers : ℕ → ℕ → List Chamber
  | 0, _ | 1, _ => []
  | 2, r => (List.range (ceiling r 2)).map (fixedCell · r) ++ [tailCell 2 r]
  | w + 3, r =>
    ((List.range (ceiling r (w + 3))).flatMap fun j =>
      (chambers (w + 2) (r - (w + 3) * j)).map (fun C => C.pin (w + 3) j)) ++
        [tailCell (w + 3) r]

private theorem smallerMass_congr {f g : ℕ → ℕ} (w : ℕ)
    (h : ∀ i, 2 ≤ i → i ≤ w → f i = g i) :
    smallerMass f w = smallerMass g w := by
  induction w using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more w _ ih =>
    rw [smallerMass, smallerMass, ih (fun i hi hwi => h i hi (by omega)), h _ (by omega) le_rfl]

private theorem chamberWeight_le {w r : ℕ} {C : Chamber} (h : C ∈ chambers w r) :
    C.tailWeight ≤ w := by
  induction w using Nat.twoStepInduction generalizing r C with
  | zero => simp [chambers] at h
  | one => simp [chambers] at h
  | more w _ ih =>
    cases w with
    | zero =>
      simp only [chambers, List.mem_append, List.mem_map, List.mem_singleton] at h
      obtain ⟨j, _, rfl⟩ | rfl := h <;> simp [fixedCell, tailCell]
    | succ w =>
      simp only [chambers, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at h
      obtain ⟨j, _, C, hC, rfl⟩ | rfl := h
      · exact Nat.le_trans (ih (C := C) hC) (by omega)
      · exact le_rfl

private theorem Chamber.pin_count_lower (C : Chamber) (x : ℕ → ℕ) {i w j : ℕ}
    (hi : i < w) : (C.pin w j).count x i = C.count x i := by
  have hn : (i == w) = false := by simp [show i ≠ w by omega]
  simp [Chamber.count, Chamber.pin, List.lookup_cons, hn]

private theorem Chamber.pin_count_at (C : Chamber) (x : ℕ → ℕ) {w j : ℕ}
    (hw : C.tailWeight < w) : (C.pin w j).count x w = j := by
  simp [Chamber.count, Chamber.pin, show ¬ w < C.tailWeight by omega,
    show w ≠ C.tailWeight by omega]

private theorem smallerMass_step (counts : ℕ → ℕ) (w : ℕ) (hw : 2 ≤ w) :
    smallerMass counts w = smallerMass counts (w - 1) + w * counts w := by
  obtain ⟨t, rfl⟩ : ∃ t, w = t + 2 := ⟨w - 2, by omega⟩
  rfl


private theorem coverTail (w r p u : ℕ) (counts : ℕ → ℕ)
    (hw : 2 ≤ w) (hr : 0 < r) (hm : p + smallerMass counts w = u + r)
    (ht : ceiling r w ≤ counts w) :
    ∃ x, (tailCell w r).singletons x = p ∧ (tailCell w r).girthOffset x = u ∧
      ∀ i, 2 ≤ i → i ≤ w → (tailCell w r).count x i = counts i := by
  let x : ℕ → ℕ := fun i =>
    if i = 0 then p else if i = 1 then counts w - ceiling r w else counts i
  have hmass := smallerMass_congr (f := x) (g := counts) (w - 1)
    (fun i hi _ => by simp [x, show i ≠ 0 by omega, show i ≠ 1 by omega])
  have he := smallerMass_step counts w hw
  have hmul := Nat.mul_sub_left_distrib w (counts w) (ceiling r w)
  have hc := (ceiling_spec r w hr (by omega)).1
  refine ⟨x, by simp [Chamber.singletons, tailCell, x, show w ≠ 0 by omega], ?_, ?_⟩
  · simp only [Chamber.girthOffset, tailCell, show w ≠ 0 by omega, ite_false, hmass]
    simp only [x, ite_true, Nat.one_ne_zero, ite_false]
    rw [hmul]
    rw [he] at hm
    have hle := Nat.mul_le_mul_left w ht
    omega
  · intro i hi hwi
    rcases eq_or_lt_of_le hwi with rfl | hlt
    · simp [Chamber.count, tailCell, x, Nat.add_sub_of_le ht]
    · simp [Chamber.count, tailCell, x, hlt, show i ≠ 0 by omega, show i ≠ 1 by omega]

/-- Every solution of the fixed-mass equation at any positive threshold
has a representation in the recursive chamber list. -/
theorem chambers_cover (w r p u : ℕ) (counts : ℕ → ℕ)
    (hw : 2 ≤ w) (hr : 0 < r) (hm : p + smallerMass counts w = u + r) :
    ∃ C ∈ chambers w r, ∃ x, C.singletons x = p ∧ C.girthOffset x = u ∧
      ∀ i, 2 ≤ i → i ≤ w → C.count x i = counts i := by
  induction w using Nat.twoStepInduction generalizing r with
  | zero => omega
  | one => omega
  | more w _ ih =>
    by_cases h : counts (w + 2) < ceiling r (w + 2)
    · have hsmall := (ceiling_spec r (w + 2) hr (by omega)).2 _ h
      cases w with
      | zero =>
        change 2 * counts 2 < r at hsmall
        refine ⟨fixedCell (counts 2) r, ?_, fun _ => u, ?_, rfl, ?_⟩
        · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr h))
        · dsimp [Chamber.singletons, fixedCell]
          simp [smallerMass] at hm
          omega
        · intro i hi hle
          have he : i = 2 := by omega
          subst i
          simp [Chamber.count, fixedCell]
      | succ w =>
        let j := counts (w + 3)
        change (w + 3) * j < r at hsmall
        have hrec : p + smallerMass counts (w + 2) = u + (r - (w + 3) * j) := by
          change p + (smallerMass counts (w + 2) + (w + 3) * j) = u + r at hm
          omega
        obtain ⟨C, hC, x, hp, hu, hx⟩ := ih _ (by omega) (by omega) hrec
        have htail := chamberWeight_le hC
        refine ⟨C.pin (w + 3) j, ?_, x, hp, hu, ?_⟩
        · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h,
            List.mem_map.mpr ⟨C, hC, rfl⟩⟩)
        · intro i hi hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact C.pin_count_at x (by omega)
          · rw [C.pin_count_lower x hlt]
            exact hx i hi (by omega)

    · refine ⟨tailCell (w + 2) r, ?_, coverTail _ _ _ _ counts hw hr hm (by omega)⟩
      cases w <;> apply List.mem_append_right <;> simp

private theorem tailCell_mass (w r : ℕ) (hw : 2 ≤ w) (hr : 0 < r) (x : ℕ → ℕ) :
    let C := tailCell w r
    C.singletons x + smallerMass (C.count x) w = C.girthOffset x + r := by
  have hmass := smallerMass_congr (f := (tailCell w r).count x) (g := x) (w - 1)
    (fun i _ h => by simp [Chamber.count, tailCell, show i < w by omega])
  dsimp only
  rw [smallerMass_step _ w hw, hmass]
  have hc := (ceiling_spec r w hr (by omega)).1
  simp only [Chamber.count, Chamber.girthOffset, Chamber.singletons, tailCell,
    show w ≠ 0 by omega, ite_false, lt_irrefl, ite_true, Nat.mul_add]
  omega

/-- Every parametrized point of a chamber lies on its family mass equation. -/
theorem chambers_sound {w r : ℕ} (hr : 0 < r) {C : Chamber} (hC : C ∈ chambers w r)
    (x : ℕ → ℕ) : C.singletons x + smallerMass (C.count x) w = C.girthOffset x + r := by
  induction w using Nat.twoStepInduction generalizing r C with
  | zero => simp [chambers] at hC
  | one => simp [chambers] at hC
  | more w _ ih =>
    cases w with
    | zero =>
      simp only [chambers, List.mem_append, List.mem_map, List.mem_singleton] at hC
      obtain ⟨j, hj, rfl⟩ | rfl := hC
      · have hb := (ceiling_spec r 2 hr (by decide)).2 j (List.mem_range.mp hj)
        simp [smallerMass, Chamber.count, Chamber.singletons, Chamber.girthOffset, fixedCell]
        omega
      · exact tailCell_mass 2 r (by decide) hr x
    | succ w =>
      simp only [chambers, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hC
      obtain ⟨j, hj, D, hD, rfl⟩ | rfl := hC
      · have hb := (ceiling_spec r (w + 3) hr (by omega)).2 j (List.mem_range.mp hj)
        have htail := chamberWeight_le hD
        have hmass := smallerMass_congr (f := (D.pin (w + 3) j).count x) (g := D.count x) (w + 2)
          (fun i _ hi => D.pin_count_lower x (by omega))
        change D.singletons x + (smallerMass ((D.pin (w + 3) j).count x) (w + 2) +
          (w + 3) * (D.pin (w + 3) j).count x (w + 3)) = D.girthOffset x + r
        rw [hmass, D.pin_count_at x (by omega), ← Nat.add_assoc, ih (by omega) hD]
        omega
      · exact tailCell_mass (w + 3) r (by omega) hr x

private def selectChamber : ℕ → ℕ → (ℕ → ℕ) → Chamber
  | 0, r, _ | 1, r, _ => tailCell 0 r
  | 2, r, counts =>
    if counts 2 < ceiling r 2 then fixedCell (counts 2) r else tailCell 2 r
  | w + 3, r, counts =>
    let j := counts (w + 3)
    if j < ceiling r (w + 3) then
      (selectChamber (w + 2) (r - (w + 3) * j) counts).pin (w + 3) j
    else tailCell (w + 3) r

private theorem selectChamber_eq {w r : ℕ} {C : Chamber} (hC : C ∈ chambers w r)
    (x : ℕ → ℕ) (counts : ℕ → ℕ)
    (hx : ∀ i, 2 ≤ i → i ≤ w → C.count x i = counts i) :
    selectChamber w r counts = C := by
  induction w using Nat.twoStepInduction generalizing r C with
  | zero => simp [chambers] at hC
  | one => simp [chambers] at hC
  | more w _ ih =>
    cases w with
    | zero =>
      simp only [chambers, List.mem_append, List.mem_map, List.mem_singleton] at hC
      obtain ⟨j, hj, rfl⟩ | rfl := hC
      · have he := hx 2 le_rfl (by decide)
        simp [Chamber.count, fixedCell] at he
        simp [selectChamber, ← he, List.mem_range.mp hj]
      · have he := hx 2 le_rfl (by decide)
        simp [Chamber.count, tailCell] at he
        simp [selectChamber, ← he, show ¬ ceiling r 2 + x 1 < ceiling r 2 by omega]
    | succ w =>
      simp only [chambers, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hC
      obtain ⟨j, hj, D, hD, rfl⟩ | rfl := hC
      · have htail := chamberWeight_le hD
        have he : counts (w + 3) = j :=
          (hx _ (by omega) le_rfl).symm.trans (D.pin_count_at x (by omega))
        have hd := ih hD (fun i hi hle => by
          rw [← D.pin_count_lower x (show i < w + 3 by omega)]
          exact hx i hi (by omega))
        simp [selectChamber, he, List.mem_range.mp hj, hd]
      · have he := hx (w + 3) (by omega) le_rfl
        simp only [Chamber.count, tailCell, lt_irrefl, ite_false, ite_true] at he
        simp [selectChamber, ← he, show ¬ ceiling r (w + 3) + x 1 < ceiling r (w + 3) by omega]

/-- The nonsingleton counts determine the chamber uniquely within a family. -/
theorem chambers_disjoint {w r : ℕ} {C D : Chamber}
    (hC : C ∈ chambers w r) (hD : D ∈ chambers w r) (x y : ℕ → ℕ)
    (h : ∀ i, 2 ≤ i → i ≤ w → C.count x i = D.count y i) : C = D := by
  have h₁ := selectChamber_eq hC x (D.count y) h
  have h₂ := selectChamber_eq hD y (D.count y) (by intros; rfl)
  exact h₁.symm.trans h₂


/-- A fixed-count all-singleton cell is excluded from the family with no heavy point.
Every tail has at least one nonsingleton point. -/
def Chamber.hasNonSingleton (C : Chamber) : Bool :=
  C.tailWeight != 0 || C.fixedCounts.any (fun (_, c) => c > 0)

open Finset

/-- Count actual points with the specified weight. -/
def classCounts {α : Type*} (S : Finset α) (a : α → ℕ) (j : ℕ) : ℕ :=
  (S.filter fun i => a i = j).card

private theorem smallerMass_eq_range_sum (counts : ℕ → ℕ) {w : ℕ} (hw : 1 ≤ w) :
    (∑ j ∈ Finset.range (w + 1), j * counts j) = counts 1 + smallerMass counts w := by
  induction w using Nat.twoStepInduction with
  | zero => omega
  | one => simp [Finset.sum_range_succ, smallerMass]
  | more w _ ih =>
    rw [Finset.sum_range_succ]
    rw [ih (by omega), smallerMass_step counts (w + 2) (by omega), Nat.add_assoc]
    rfl

theorem point_mass_eq_count_mass {α : Type*} (S : Finset α) (a : α → ℕ) {w : ℕ} (hw : 1 ≤ w)
    (hcap : ∀ i ∈ S, a i ≤ w) :
    (∑ i ∈ S, a i) = classCounts S a 1 + smallerMass (classCounts S a) w := by
  have hm (i : α) (hi : i ∈ S) : a i ∈ Finset.range (w + 1) :=
    Finset.mem_range.mpr (by have := hcap i hi; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hm, ← smallerMass_eq_range_sum _ hw]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (∑ i ∈ S.filter (fun i => a i = j), a i) =
    ∑ _i ∈ S.filter (fun i => a i = j), j from
    Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
  simp [classCounts, Nat.mul_comm]

end DaisyRips.CorankThreeCapTen
