/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SingularStraightening

open Convexity
open scoped unitInterval Topology.Homotopy BigOperators

namespace DaisyRips

noncomputable section

private def cubeSimplexWeights : (n : ℕ) → (Fin n → I) → Fin (n + 1) → ℝ
  | 0, _ => fun _ => 1
  | n + 1, z => Fin.cons (z 0 : ℝ)
      (fun i => (1 - (z 0 : ℝ)) * cubeSimplexWeights n (z ∘ Fin.succ) i)

private theorem cubeSimplexWeights_nonneg (n : ℕ) (z : Fin n → I) (i : Fin (n + 1)) :
    0 ≤ cubeSimplexWeights n z i := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    refine Fin.cases (z 0).prop.1 (fun j => ?_) i
    exact mul_nonneg (sub_nonneg.mpr (z 0).prop.2) (ih _ _)

private theorem cubeSimplexWeights_sum (n : ℕ) (z : Fin n → I) :
    ∑ i, cubeSimplexWeights n z i = 1 := by
  induction n with
  | zero => simp [cubeSimplexWeights]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [cubeSimplexWeights, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, mul_one]
    ring

private theorem cubeSimplexWeights_continuous (n : ℕ) (i : Fin (n + 1)) :
    Continuous (fun z : Fin n → I => cubeSimplexWeights n z i) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_subtype_val.comp (continuous_apply 0)
    · exact (continuous_const.sub (continuous_subtype_val.comp (continuous_apply 0))).mul
        ((ih j).comp (continuous_pi fun j => continuous_apply j.succ))

/-- The ordered barycentric parametrization of a simplex by a closed cube.
At each coordinate take the specified fraction of the remaining weight. -/
def cubeToSimplex (n : ℕ) : C((Fin n → I), StdSimplex ℝ (Fin (n + 1))) :=
  ⟨fun z => ⟨Finsupp.equivFunOnFinite.symm (cubeSimplexWeights n z), cubeSimplexWeights_nonneg n z,
    by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact cubeSimplexWeights_sum n z⟩,
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff.mpr
      (continuous_pi (cubeSimplexWeights_continuous n))⟩

@[simp]
private theorem cubeToSimplex_weights (n : ℕ) (z : Fin n → I) (i : Fin (n + 1)) :
    (cubeToSimplex n z).weights i = cubeSimplexWeights n z i := rfl

private theorem cubeSimplexWeights_insertZero (n : ℕ) (i : Fin (n + 1)) (z : Fin n → I) :
    cubeSimplexWeights (n + 1) (i.insertNth 0 z) i.castSucc = 0 ∧
      ∀ j : Fin (n + 1), cubeSimplexWeights (n + 1) (i.insertNth 0 z) (i.castSucc.succAbove j) =
        cubeSimplexWeights n z j := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    constructor
    · simp [cubeSimplexWeights]
    · intro j
      rw [Fin.eq_zero j]
      simp [cubeSimplexWeights]
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      constructor
      · simp [cubeSimplexWeights]
      · intro j
        simp [cubeSimplexWeights, Function.comp_def]
    | succ i =>
      have hi := ih i (z ∘ Fin.succ)
      have hcons : i.succ.insertNth (0 : I) z =
          Fin.cons (α := fun _ => I) (z 0) (i.insertNth 0 (z ∘ Fin.succ)) := by
        conv_lhs => rw [← Fin.cons_self_tail z]
        exact Fin.insertNth_succ_cons i 0 (z 0) (Fin.tail z)
      have hz : (i.succ.insertNth (0 : I) z) ∘ Fin.succ =
          i.insertNth 0 (z ∘ Fin.succ) := by
        rw [hcons]
        exact Fin.tail_cons _ _
      have hzero : Fin.insertNth (α := fun _ => I) i.succ 0 z 0 = z 0 := by
        rw [hcons, Fin.cons_zero]
      constructor
      · rw [Fin.castSucc_succ]
        change (1 - (↑(Fin.insertNth (α := fun _ => I) i.succ 0 z 0) : ℝ)) *
          cubeSimplexWeights (n + 1) (i.succ.insertNth 0 z ∘ Fin.succ) i.castSucc = 0
        rw [hzero, hz, hi.1, mul_zero]
      · intro j
        induction j using Fin.cases with
        | zero => simpa [cubeSimplexWeights, Fin.castSucc_succ] using congrArg Subtype.val hzero
        | succ j =>
          rw [Fin.castSucc_succ, Fin.succ_succAbove_succ]
          change (1 - (↑(Fin.insertNth (α := fun _ => I) i.succ 0 z 0) : ℝ)) *
            cubeSimplexWeights (n + 1) (i.succ.insertNth 0 z ∘ Fin.succ) (i.castSucc.succAbove j) =
              (1 - (z 0 : ℝ)) * cubeSimplexWeights n (z ∘ Fin.succ) j
          rw [hzero, hz, hi.2 j]

/-- Inserting a zero cube coordinate inserts the corresponding zero
barycentric coordinate, leaving all other weights unchanged. -/
theorem cubeToSimplex_insertZero (n : ℕ) (i : Fin (n + 1)) (z : Fin n → I) :
    (cubeToSimplex (n + 1) (i.insertNth 0 z)).weights i.castSucc = 0 ∧
      ∀ j : Fin (n + 1), (cubeToSimplex (n + 1) (i.insertNth 0 z)).weights
        (i.castSucc.succAbove j) = (cubeToSimplex n z).weights j :=
  cubeSimplexWeights_insertZero n i z

private theorem cubeSimplexWeights_of_one (n : ℕ) (z : Fin n → I) (i : Fin n)
    (hi : z i = 1) (j : Fin (n + 1)) (hij : i.val < j.val) :
    cubeSimplexWeights n z j = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hj : j ≠ 0 := by
      intro he
      subst j
      exact Nat.not_lt_zero _ hij
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
    induction i using Fin.cases with
    | zero => simp [cubeSimplexWeights, hi]
    | succ i =>
      simp only [cubeSimplexWeights, Fin.cons_succ]
      rw [ih (z ∘ Fin.succ) i hi j (by simpa using hij), mul_zero]

/-- At an upper cube face, all weights after the fixed coordinate vanish. -/
theorem cubeToSimplex_of_one (n : ℕ) (z : Fin n → I) (i : Fin n)
    (hi : z i = 1) (j : Fin (n + 1)) (hij : i.val < j.val) :
    (cubeToSimplex n z).weights j = 0 :=
  cubeSimplexWeights_of_one n z i hi j hij

/-- At the final upper cube face the final barycentric coordinate is zero
and the other weights match the lower-dimensional parametrization. -/
theorem cubeToSimplex_snoc_one (n : ℕ) (z : Fin n → I) :
    (cubeToSimplex (n + 1) (Fin.snoc z 1)).weights (Fin.last (n + 1)) = 0 ∧
      ∀ j : Fin (n + 1), (cubeToSimplex (n + 1) (Fin.snoc z 1)).weights j.castSucc =
        (cubeToSimplex n z).weights j := by
  constructor
  · exact cubeToSimplex_of_one _ _ (Fin.last n) (Fin.snoc_last _ _) _ (by simp)
  · intro j
    induction n with
    | zero =>
      rw [Fin.eq_zero j]
      change (↑(Fin.snoc (α := fun _ => I) z 1 0) : ℝ) = 1
      exact congrArg Subtype.val (Fin.snoc_last (α := fun _ => I) (1 : I) z)
    | succ n ih =>
      have hz : Fin.snoc z (1 : I) ∘ Fin.succ =
          Fin.snoc (z ∘ Fin.succ) 1 := by
        funext k
        induction k using Fin.lastCases with
        | last => simp
        | cast k => simp [← Fin.castSucc_succ]
      induction j using Fin.cases with
      | zero => simp [cubeSimplexWeights, Fin.snoc_apply_zero]
      | succ j =>
        simp only [cubeToSimplex_weights, cubeSimplexWeights, Fin.castSucc_succ, Fin.cons_succ, hz,
          Fin.snoc_apply_zero]
        exact congrArg (fun r : ℝ => (1 - (z 0 : ℝ)) * r) (ih (z ∘ Fin.succ) j)


private theorem cubeSimplexWeights_surjective (n : ℕ) (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ z : Fin n → I, cubeSimplexWeights n z = w := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, funext fun i => by
      rw [Fin.eq_zero i]
      simpa [cubeSimplexWeights] using hs.symm⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hs
    have h₀ : w 0 ≤ 1 := by
      linarith [Finset.sum_nonneg (fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) => hw i.succ)]
    let t : I := ⟨w 0, hw 0, h₀⟩
    by_cases h : w 0 = 1
    · refine ⟨Fin.cons t (fun _ => 0), funext fun i => ?_⟩
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        change (1 - w 0) * _ = w i.succ
        have hi : w i.succ ≤ ∑ j : Fin (n + 1), w j.succ :=
          Finset.single_le_sum (f := fun j : Fin (n + 1) => w j.succ) (fun j _ => hw j.succ)
            (Finset.mem_univ i)
        rw [h, sub_self, zero_mul]
        linarith [hw i.succ]
    · have hpos : 0 < 1 - w 0 := sub_pos.mpr (lt_of_le_of_ne h₀ h)
      obtain ⟨z, hz⟩ := ih (fun i => w i.succ / (1 - w 0))
        (fun i => div_nonneg (hw _) hpos.le) (by
          rw [← Finset.sum_div, div_eq_iff (ne_of_gt hpos)]
          linarith)
      refine ⟨Fin.cons t z, funext fun i => ?_⟩
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        change (1 - w 0) * cubeSimplexWeights n (Fin.tail (Fin.cons (α := fun _ => I) t z)) i = w i.succ
        rw [Fin.tail_cons, hz]
        rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hpos)]

/-- Every simplex point has at least one preimage in the cube. -/
theorem cubeToSimplex_surjective (n : ℕ) : Function.Surjective (cubeToSimplex n) := by
  intro w
  obtain ⟨z, hz⟩ := cubeSimplexWeights_surjective n w.weights w.nonneg w.total_of_fintype
  exact ⟨z, StdSimplex.ext (Finsupp.ext (congr_fun hz))⟩

private theorem cubeSimplexWeights_pos_iff (n : ℕ) (z : Fin n → I) :
    (∀ i, 0 < cubeSimplexWeights n z i) ↔ ∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) < 1 := by
  induction n with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ _ => zero_lt_one⟩
  | succ n ih =>
    constructor
    · intro h
      have hzero : 0 < (z 0 : ℝ) := h 0
      have hpos : 0 < 1 - (z 0 : ℝ) := by
        have hw : 0 < (1 - (z 0 : ℝ)) * cubeSimplexWeights n (z ∘ Fin.succ) (Fin.last n) :=
          h (Fin.last n).succ
        by_contra hp
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp)
          (cubeSimplexWeights_nonneg n _ _))) hw
      have htail := (ih (z ∘ Fin.succ)).mp fun i =>
        pos_of_mul_pos_right (h i.succ) hpos.le
      exact fun i => Fin.cases ⟨hzero, sub_pos.mp hpos⟩ htail i
    · intro h i
      refine Fin.cases (h 0).1 (fun j => ?_) i
      exact mul_pos (sub_pos.mpr (h 0).2) ((ih _).mpr (fun j => h j.succ) j)

/-- The parametrization sends exactly the cube boundary to the simplex boundary. -/
theorem cubeToSimplex_mem_boundary_iff (n : ℕ) (z : Fin n → I) :
    cubeToSimplex n z ∈ simplexCoordinateBoundary n ↔ z ∈ Cube.boundary (Fin n) := by
  refine not_iff_not.mp ?_
  change (¬ ∃ i, (cubeToSimplex n z).weights i = 0) ↔ ¬ ∃ i, z i = 0 ∨ z i = 1
  push Not
  refine Iff.trans ?_ (Iff.trans (cubeSimplexWeights_pos_iff n z) ?_)
  · exact forall_congr' fun i =>
      ⟨fun hi => lt_of_le_of_ne (cubeSimplexWeights_nonneg n z i) (Ne.symm hi), ne_of_gt⟩
  · refine forall_congr' fun i => ?_
    have h₀ : (z i : ℝ) = 0 ↔ z i = 0 := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have h₁ : (z i : ℝ) = 1 ↔ z i = 1 := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    exact and_congr
      ⟨fun h e => (ne_of_gt h) (h₀.mpr e), fun h =>
        lt_of_le_of_ne (z i).prop.1 (Ne.symm (fun e => h (h₀.mp e)))⟩
      ⟨fun h e => (ne_of_lt h) (h₁.mpr e), fun h =>
        lt_of_le_of_ne (z i).prop.2 (fun e => h (h₁.mp e))⟩

private theorem cubeSimplexWeights_inj_of_positive (n : ℕ) (z w : Fin n → I)
    (hz : ∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) < 1)
    (he : cubeSimplexWeights n z = cubeSimplexWeights n w) : z = w := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have hhead : z 0 = w 0 := Subtype.ext (congr_fun he 0)
    have htail : z ∘ Fin.succ = w ∘ Fin.succ := by
      apply ih _ _ (fun i => hz i.succ)
      funext i
      have h := congr_fun he i.succ
      change (1 - (z 0 : ℝ)) * cubeSimplexWeights n (z ∘ Fin.succ) i =
        (1 - (w 0 : ℝ)) * cubeSimplexWeights n (w ∘ Fin.succ) i at h
      rw [← hhead] at h
      exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr (hz 0).2)) h
    funext i
    exact Fin.cases hhead (congr_fun htail) i

/-- The parametrization is injective on the interior of the cube. -/
theorem cubeToSimplex_inj_of_interior (n : ℕ) {z w : Fin n → I}
    (hz : z ∉ Cube.boundary (Fin n)) (he : cubeToSimplex n z = cubeToSimplex n w) : z = w := by
  apply cubeSimplexWeights_inj_of_positive n z w
  · apply (cubeSimplexWeights_pos_iff n z).mp
    have h := mt (cubeToSimplex_mem_boundary_iff n z).mp hz
    exact fun i => lt_of_le_of_ne (cubeSimplexWeights_nonneg n z i) fun hzero =>
      h ⟨i, hzero.symm⟩
  · exact funext fun i => congrArg (fun y : StdSimplex ℝ (Fin (n + 1)) => y.weights i) he

private theorem cubeToSimplexSphere_factors (n : ℕ) :
    Function.FactorsThrough ((simplexBoundarySphere n).comp (cubeToSimplex (n + 1)))
      (cubeBoundarySphere (n + 1)) := by
  intro z w h
  obtain rfl | ⟨hz, hw⟩ := cubeBoundarySphere_eq_iff.mp h
  · rfl
  · exact (simplexBoundarySphere_eq_iff n).mpr (Or.inr
      ⟨(cubeToSimplex_mem_boundary_iff _ _).mpr hz, (cubeToSimplex_mem_boundary_iff _ _).mpr hw⟩)

/-- Ordered barycentric parametrization induces a homeomorphism of the two
sphere quotients. -/
def cubeToSimplexSphere (n : ℕ) : EuclideanSphereModel (n + 1) ≃ₜ EuclideanSphereModel (n + 1) := by
  let f := (simplexBoundarySphere n).comp (cubeToSimplex (n + 1))
  let p := cubeBoundarySphere (n + 1)
  have hq := cubeBoundarySphere_isQuotientMap (n + 1) (Nat.succ_pos n)
  have hf := cubeToSimplexSphere_factors n
  let g := hq.lift f hf
  have hg (z : Fin (n + 1) → I) : g (p z) = f z :=
    ContinuousMap.congr_fun (hq.lift_comp f hf) z
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨?_, ?_⟩) g.continuous
  · intro a b hab
    obtain ⟨z, rfl⟩ := hq.surjective a
    obtain ⟨w, rfl⟩ := hq.surjective b
    rw [hg, hg] at hab
    obtain he | ⟨hz, hw⟩ := (simplexBoundarySphere_eq_iff n).mp hab
    · by_cases hz : z ∈ Cube.boundary (Fin (n + 1))
      · apply cubeBoundarySphere_eq_iff.mpr
        exact Or.inr ⟨hz, (cubeToSimplex_mem_boundary_iff _ _).mp
          (he ▸ (cubeToSimplex_mem_boundary_iff _ _).mpr hz)⟩
      · exact congrArg p (cubeToSimplex_inj_of_interior _ hz he)
    · exact cubeBoundarySphere_eq_iff.mpr (Or.inr
        ⟨(cubeToSimplex_mem_boundary_iff _ _).mp hz, (cubeToSimplex_mem_boundary_iff _ _).mp hw⟩)
  · intro a
    obtain ⟨w, rfl⟩ := (simplexBoundarySphere_isQuotientMap n).surjective a
    obtain ⟨z, rfl⟩ := cubeToSimplex_surjective (n + 1) w
    exact ⟨p z, hg z⟩

theorem cubeToSimplexSphere_apply (n : ℕ) (z : Fin (n + 1) → I) :
    cubeToSimplexSphere n (cubeBoundarySphere (n + 1) z) =
      simplexBoundarySphere n (cubeToSimplex (n + 1) z) := by
  exact ContinuousMap.congr_fun
    ((cubeBoundarySphere_isQuotientMap (n + 1) (Nat.succ_pos n)).lift_comp
      ((simplexBoundarySphere n).comp (cubeToSimplex (n + 1))) (cubeToSimplexSphere_factors n)) z

theorem cubeToSimplexSphere_basepoint (n : ℕ) :
    cubeToSimplexSphere n (euclideanSphereBasepoint (n + 1)) = euclideanSphereBasepoint (n + 1) := by
  let z : Fin (n + 1) → I := fun _ => 0
  have hz : z ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  calc
    _ = cubeToSimplexSphere n (cubeBoundarySphere (n + 1) z) :=
      congrArg (cubeToSimplexSphere n) (cubeBoundarySphere_on_boundary hz).symm
    _ = _ := (cubeToSimplexSphere_apply n z).trans (simplexBoundarySphere_on_boundary n
      ((cubeToSimplex_mem_boundary_iff _ _).mpr hz))

end

end DaisyRips
