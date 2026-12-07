/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CubeToSimplex
import DaisyRips.Topology.CubicalBoundarySum

open Convexity DaisyRips.CubicalBoundaryMap
open scoped unitInterval Topology.Homotopy BigOperators

namespace DaisyRips

noncomputable section

/-- Inclusion of the face opposite the specified vertex. -/
def simplexCoordinateFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

@[simp]
theorem simplexCoordinateFaceMap_weight_missing {n : ℕ} (i : Fin (n + 2))
    (z : StdSimplex ℝ (Fin (n + 1))) : (simplexCoordinateFaceMap i z).weights i = 0 :=
  Finsupp.mapDomain_of_notMem_range z.weights i (by simp)

@[simp]
theorem simplexCoordinateFaceMap_weight {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (z : StdSimplex ℝ (Fin (n + 1))) : (simplexCoordinateFaceMap i z).weights (i.succAbove j) = z.weights j :=
  Finsupp.mapDomain_apply_of_injective i.succAbove_right_injective z.weights j

/-- A point with a vanishing weight is the image of the corresponding face. -/
theorem exists_simplexCoordinateFaceMap_eq {n : ℕ} (i : Fin (n + 2))
    {z : StdSimplex ℝ (Fin (n + 2))} (hz : z.weights i = 0) :
    ∃ y, simplexCoordinateFaceMap i y = z := by
  let w := Finsupp.equivFunOnFinite.symm (fun j => z.weights (i.succAbove j))
  have hs : ∑ j : Fin (n + 1), z.weights (i.succAbove j) = 1 := by
    have h := z.total_of_fintype
    rw [Fin.sum_univ_succAbove z.weights i, hz, zero_add] at h
    exact h
  let y : StdSimplex ℝ (Fin (n + 1)) := ⟨w, fun j => z.nonneg _, by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact hs⟩
  refine ⟨y, StdSimplex.ext (Finsupp.ext fun j => ?_)⟩
  induction j using Fin.succAboveCases i with
  | x => rw [simplexCoordinateFaceMap_weight_missing, hz]
  | p j => rw [simplexCoordinateFaceMap_weight]; rfl

private theorem cubeToSimplex_insertNth_face (n : ℕ) (i : Fin (n + 1)) (z : Fin n → I) :
    cubeToSimplex (n + 1) (i.insertNth 0 z) = simplexCoordinateFaceMap i.castSucc (cubeToSimplex n z) := by
  apply StdSimplex.ext
  apply Finsupp.ext
  intro j
  induction j using Fin.succAboveCases i.castSucc with
  | x => rw [simplexCoordinateFaceMap_weight_missing]; exact (cubeToSimplex_insertZero n i z).1
  | p j => rw [simplexCoordinateFaceMap_weight]; exact (cubeToSimplex_insertZero n i z).2 j

private theorem cubeToSimplex_last_face (n : ℕ) (z : Fin n → I) :
    cubeToSimplex (n + 1) (Fin.snoc z 1) = simplexCoordinateFaceMap (Fin.last (n + 1)) (cubeToSimplex n z) := by
  apply StdSimplex.ext
  apply Finsupp.ext
  intro j
  induction j using Fin.succAboveCases (Fin.last (n + 1)) with
  | x => rw [simplexCoordinateFaceMap_weight_missing]; exact (cubeToSimplex_snoc_one n z).1
  | p j => rw [simplexCoordinateFaceMap_weight, Fin.succAbove_last]; exact (cubeToSimplex_snoc_one n z).2 j

variable {X : Type*} [TopologicalSpace X] {x : X}

private theorem simplexCoordinateFaceMap_boundary {n : ℕ} (i : Fin (n + 2))
    (z : StdSimplex ℝ (Fin (n + 1))) (hz : z ∈ simplexCoordinateBoundary n) :
    ∃ j ≠ i, (simplexCoordinateFaceMap i z).weights j = 0 := by
  obtain ⟨j, hj⟩ := hz
  exact ⟨i.succAbove j, Fin.succAbove_ne _ _, (simplexCoordinateFaceMap_weight i j z).trans hj⟩

/-- The based cube loop obtained from a simplex whose boundary is constant. -/
def simplexCubeLoop (n : ℕ) (s : C(StdSimplex ℝ (Fin (n + 1)), X))
    (hs : ∀ z ∈ simplexCoordinateBoundary n, s z = x) : GenLoop (Fin n) X x :=
  ⟨s.comp (cubeToSimplex n), fun z hz => hs _ ((cubeToSimplex_mem_boundary_iff n z).mpr hz)⟩

variable {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 3)), X))
variable (hs : ∀ z (i j : Fin (n + 3)), i ≠ j → z.weights i = 0 → z.weights j = 0 → s z = x)

/-- A face of a simplex whose codimension-two faces all send to the basepoint. -/
def simplexFaceCubeLoop (i : Fin (n + 3)) : GenLoop (Fin (n + 1)) X x :=
  simplexCubeLoop (n + 1) (s.comp (simplexCoordinateFaceMap i)) fun z hz => by
    obtain ⟨j, hij, hj⟩ := simplexCoordinateFaceMap_boundary i z hz
    exact hs _ j i hij hj (simplexCoordinateFaceMap_weight_missing i z)

private theorem cubeToSimplex_weight_zero {n : ℕ} (z : Fin n → I) (i : Fin n) (hi : z i = 0) :
    (cubeToSimplex n z).weights i.castSucc = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hz : z = i.insertNth (0 : I) (z ∘ i.succAbove) := by
      symm
      exact Fin.insertNth_eq_iff.mpr ⟨hi.symm, rfl⟩
    rw [hz]
    exact (cubeToSimplex_insertZero n i _).1

private def simplexCubicalBoundaryMap : CubicalBoundaryMap (Fin (n + 1)) X x where
  map := s.comp ((cubeToSimplex (n + 2)).comp
    ⟨fun p : I × (Fin (n + 1) → I) => Fin.snoc p.2 p.1, by
      apply continuous_pi
      intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using
          (continuous_fst : Continuous (Prod.fst : I × (Fin (n + 1) → I) → I))
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact ((continuous_apply i).comp
          (continuous_snd : Continuous (Prod.snd : I × (Fin (n + 1) → I) → Fin (n + 1) → I)))⟩)
  ends t ht z hz := by
    rcases ht with rfl | rfl
    · change s (cubeToSimplex (n + 2) (Fin.snoc z 0)) = x
      rw [← Fin.insertNth_last', cubeToSimplex_insertNth_face]
      exact GenLoop.boundary (simplexFaceCubeLoop s hs (Fin.last (n + 1)).castSucc) z hz
    · change s (cubeToSimplex (n + 2) (Fin.snoc z 1)) = x
      rw [cubeToSimplex_last_face]
      exact GenLoop.boundary (simplexFaceCubeLoop s hs (Fin.last (n + 2))) z hz
  upper t z i hi := by
    change s (cubeToSimplex (n + 2) (Fin.snoc z t)) = x
    let j : Fin (n + 3) := (Fin.last (n + 1)).castSucc
    let k : Fin (n + 3) := Fin.last (n + 2)
    have h := (Fin.snoc_castSucc (α := fun _ => I) t z i).trans hi
    have hij : i.castSucc.val < j.val := by
      have := i.isLt
      simpa [j] using this
    exact hs _ j k (Fin.castSucc_ne_last _)
      (cubeToSimplex_of_one _ _ i.castSucc h _ hij)
      (cubeToSimplex_of_one _ _ i.castSucc h _ (hij.trans (by simp [j, k])))
  corner t z i j hij hi hj := by
    change s (cubeToSimplex (n + 2) (Fin.snoc z t)) = x
    exact hs _ i.castSucc.castSucc j.castSucc.castSucc
      (fun he => hij (Fin.castSucc_injective _ (Fin.castSucc_injective _ he)))
      (cubeToSimplex_weight_zero _ _ ((Fin.snoc_castSucc (α := fun _ => I) t z i).trans hi))
      (cubeToSimplex_weight_zero _ _ ((Fin.snoc_castSucc (α := fun _ => I) t z j).trans hj))

private theorem sideInput_eq {n : ℕ} (z : Fin (n + 1) → I) (i : Fin (n + 1)) :
    Fin.snoc (Function.update z i 0) (z i) =
      Fin.insertNth (α := fun _ => I) i.castSucc 0 (z ∘ Fin.cycleIcc i (Fin.last n)) := by
  symm
  apply (Fin.insertNth_eq_iff).mpr
  constructor
  · rw [Fin.snoc_castSucc, Function.update_self]
  · funext j
    symm
    change Fin.snoc (α := fun _ => I) (Function.update z i 0) (z i) (i.castSucc.succAbove j) =
      z (Fin.cycleIcc i (Fin.last n) j)
    by_cases h : j < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h),
        Fin.snoc_castSucc, Function.update_of_ne (Fin.ne_of_lt h), Fin.cycleIcc_of_lt h]
    · have h' := le_of_not_gt h
      by_cases hj : j = Fin.last n
      · subst j
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h'),
          Fin.succ_last, Fin.snoc_last, Fin.cycleIcc_of_last h']
      · have hj' := Fin.lt_last_iff_ne_last.mpr hj
        have hval : (j + 1).val = j.val + 1 := Fin.val_add_one_of_lt' (by
          change j.val < n at hj'
          omega)
        have hje : j.succ = (j + 1).castSucc := Fin.ext hval.symm
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h'), hje,
          Fin.snoc_castSucc, Fin.cycleIcc_of_ge_of_lt h' hj']
        apply Function.update_of_ne
        intro he
        have he' := congrArg Fin.val he
        rw [hval] at he'
        change i.val ≤ j.val at h'
        omega

private theorem simplexCubicalBoundaryMap_side (i : Fin (n + 1)) :
    (simplexCubicalBoundaryMap s hs).side i =
      GenLoop.congr x (Fin.cycleIcc i (Fin.last n))
        (simplexFaceCubeLoop s hs i.castSucc.castSucc) := by
  ext z
  change s (cubeToSimplex (n + 2) (Fin.snoc (Function.update z i 0) (z i))) =
    s (simplexCoordinateFaceMap i.castSucc.castSucc (cubeToSimplex (n + 1) (z ∘ Fin.cycleIcc i (Fin.last n))))
  rw [sideInput_eq, cubeToSimplex_insertNth_face]

private theorem neg_one_pow_split (n k : ℕ) (hk : k ≤ n) :
    (-1 : ℤ) ^ n * (-1) ^ k = (-1) ^ (n - k) := by
  have h : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, mul_assoc, h, mul_one]

/-- The alternating sum of the based classes of the faces of a simplex
vanishes when all its codimension-two faces are constant. -/
theorem simplexFaceCubeLoop_alternating_sum (hn : 0 < n) :
    let : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • loopClass (simplexFaceCubeLoop s hs i) = 0 := by
  let : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let H := simplexCubicalBoundaryMap s hs
  let a := fun i : Fin (n + 3) => loopClass (simplexFaceCubeLoop s hs i)
  have h₀ : H.endpoint 0 (Or.inl rfl) = simplexFaceCubeLoop s hs (Fin.last (n + 1)).castSucc := by
    ext z
    change s (cubeToSimplex (n + 2) (Fin.snoc z 0)) = _
    rw [← Fin.insertNth_last', cubeToSimplex_insertNth_face]
    rfl
  have h₁ : H.endpoint 1 (Or.inr rfl) = simplexFaceCubeLoop s hs (Fin.last (n + 2)) := by
    ext z
    change s (cubeToSimplex (n + 2) (Fin.snoc z 1)) = _
    rw [cubeToSimplex_last_face]
    rfl
  have h := H.boundary_sum
  have hside (i : Fin (n + 1)) :
      loopClass (H.side i) = (-1 : ℤ) ^ (n - i.val) • a i.castSucc.castSucc := by
    rw [simplexCubicalBoundaryMap_side, loopClass_perm, Fin.sign_cycleIcc_of_le (Fin.le_last i)]
    rfl
  simp only [h₀, h₁, hside] at h
  change a (Fin.last (n + 1)).castSucc = a (Fin.last (n + 2)) +
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (n - i.val) • a i.castSucc.castSucc at h
  change ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • a i = 0
  have hsign : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have hn' : (-1 : ℤ) ^ n * (-1) ^ (n + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, hsign, one_mul]
  have hn'' : (-1 : ℤ) ^ n * (-1) ^ (n + 2) = 1 := by
    rw [pow_succ, ← mul_assoc, hn']
    norm_num
  have hzero : (-1 : ℤ) ^ n • (∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • a i) = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, smul_add, smul_add, Finset.smul_sum]
    simp only [Fin.val_castSucc, Fin.val_last, smul_smul, hn', hn'', one_smul, neg_one_zsmul]
    simp_rw [neg_one_pow_split n _ (Nat.le_of_lt_succ (Fin.isLt _))]
    rw [h]
    abel
  simpa only [smul_smul, hsign, one_smul, smul_zero] using
    congrArg (fun u => (-1 : ℤ) ^ n • u) hzero

end

end DaisyRips
