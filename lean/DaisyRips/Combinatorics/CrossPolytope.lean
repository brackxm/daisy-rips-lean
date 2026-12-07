/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CliqueCoverTopology

open ContinuousMap Convexity

namespace DaisyRips

/-- The cross-polytope graph has two opposite vertices per coordinate axis;
vertices are adjacent exactly when their axes differ. -/
def crossPolytopeGraph (d : ℕ) : SimpleGraph (Fin (d+1) × Bool) where
  Adj x y := x.1≠y.1
  symm.symm _ _ h := h.symm
  loopless.irrefl _ := by simp

abbrev CrossPolytopeRealization (d : ℕ) := geometricRealization (cliqueComplex (crossPolytopeGraph d))

theorem crossPolytope_face_iff (d : ℕ) (S : Finset (Fin (d+1) × Bool)) :
    S∈cliqueComplex (crossPolytopeGraph d) ↔
      S.Nonempty ∧ ∀ i,¬((i,true)∈S ∧ (i,false)∈S) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i ⟨ht,hf⟩
    exact h.2 ht hf (by simp) rfl
  · rintro ⟨hne,hopp⟩
    refine ⟨hne,?_⟩
    rintro ⟨i,b⟩ hi ⟨j,c⟩ hj hne
    change i≠j
    intro h
    subst j
    cases b <;> cases c <;> simp_all

theorem crossPolytope_opposite_weights (d : ℕ) (x : CrossPolytopeRealization d) (i : Fin (d+1)) :
    x.1.weights (i,true)=0 ∨ x.1.weights (i,false)=0 := by
  by_contra h
  push Not at h
  exact ((crossPolytope_face_iff d _).mp x.2).2 i
    ⟨Finsupp.mem_support_iff.mpr h.1,Finsupp.mem_support_iff.mpr h.2⟩

/-- Signed axis coordinates of an actual cross-polytope simplex. -/
noncomputable def crossPolytopeSigned (d : ℕ) (x : CrossPolytopeRealization d) :
    EuclideanSpace ℝ (Fin (d+1)) :=
  WithLp.toLp 2 (fun i => x.1.weights (i,true)-x.1.weights (i,false))

@[simp] theorem crossPolytopeSigned_apply (d : ℕ) (x : CrossPolytopeRealization d) (i : Fin (d+1)) :
    crossPolytopeSigned d x i=x.1.weights (i,true)-x.1.weights (i,false) := rfl

theorem crossPolytopeSigned_pos (d : ℕ) (x : CrossPolytopeRealization d) (i : Fin (d+1)) :
    max (crossPolytopeSigned d x i) 0=x.1.weights (i,true) := by
  rcases crossPolytope_opposite_weights d x i with ht|hf
  · simp [crossPolytopeSigned_apply,ht]
  · simp [crossPolytopeSigned_apply,hf]

theorem crossPolytopeSigned_neg (d : ℕ) (x : CrossPolytopeRealization d) (i : Fin (d+1)) :
    max (-(crossPolytopeSigned d x i)) 0=x.1.weights (i,false) := by
  rcases crossPolytope_opposite_weights d x i with ht|hf
  · simp [crossPolytopeSigned_apply,ht]
  · simp [crossPolytopeSigned_apply,hf]

theorem crossPolytopeSigned_abs (d : ℕ) (x : CrossPolytopeRealization d) (i : Fin (d+1)) :
    |crossPolytopeSigned d x i|=x.1.weights (i,true)+x.1.weights (i,false) := by
  rcases crossPolytope_opposite_weights d x i with ht|hf
  · simp [crossPolytopeSigned_apply,ht,abs_of_nonneg (x.1.nonneg (i,false))]
  · simp [crossPolytopeSigned_apply,hf,abs_of_nonneg (x.1.nonneg (i,true))]

/-- Opposite-support exclusion turns total probability mass into exact l1
normalization of the signed vector. -/
theorem crossPolytopeSigned_l1 (d : ℕ) (x : CrossPolytopeRealization d) :
    ∑ i,|crossPolytopeSigned d x i|=1 := by
  simp_rw [crossPolytopeSigned_abs]
  have h := x.1.total_of_fintype
  rw [Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_bool] using h

theorem crossPolytopeSigned_ne_zero (d : ℕ) (x : CrossPolytopeRealization d) :
    crossPolytopeSigned d x≠0 := by
  intro h
  have ht := crossPolytopeSigned_l1 d x
  rw [h] at ht
  simp at ht

theorem continuous_crossPolytopeSigned (d : ℕ) : Continuous (crossPolytopeSigned d) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).comp
  apply continuous_pi
  intro i
  exact ((StdSimplex.continuous_weights_apply ℝ (i,true)).comp continuous_subtype_val).sub
    ((StdSimplex.continuous_weights_apply ℝ (i,false)).comp continuous_subtype_val)

/-- Euclidean normalization gives an actual continuous sphere-valued map. -/
noncomputable def crossPolytopeSphereMap (d : ℕ) : C(CrossPolytopeRealization d,EuclideanSphereModel d) := by
  have hn (x) : ‖crossPolytopeSigned d x‖≠0 := norm_ne_zero_iff.mpr (crossPolytopeSigned_ne_zero d x)
  refine ⟨fun x => ⟨‖crossPolytopeSigned d x‖⁻¹ • crossPolytopeSigned d x,?_⟩,?_⟩
  · change ‖‖crossPolytopeSigned d x‖⁻¹ • crossPolytopeSigned d x-0‖=1
    simp only [sub_zero,norm_smul,norm_inv,norm_norm]
    exact inv_mul_cancel₀ (hn x)
  · apply Continuous.subtype_mk
    exact ((continuous_crossPolytopeSigned d).norm.inv₀ hn).smul (continuous_crossPolytopeSigned d)

theorem crossPolytopeSphereMap_l1 (d : ℕ) (x : CrossPolytopeRealization d) :
    ∑ i,|((crossPolytopeSphereMap d x).1 i)|=‖crossPolytopeSigned d x‖⁻¹ := by
  change (∑ i,|‖crossPolytopeSigned d x‖⁻¹ * crossPolytopeSigned d x i|)=_
  simp_rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (crossPolytopeSigned d x)))]
  rw [← Finset.mul_sum,crossPolytopeSigned_l1,mul_one]

theorem crossPolytopeSphereMap_injective (d : ℕ) : Function.Injective (crossPolytopeSphereMap d) := by
  intro x y h
  have hn := congrArg (fun z : EuclideanSphereModel d => ∑ i,|z.1 i|) h
  rw [crossPolytopeSphereMap_l1,crossPolytopeSphereMap_l1] at hn
  have he : ‖crossPolytopeSigned d x‖=‖crossPolytopeSigned d y‖ := inv_injective hn
  have hcoord (i) : crossPolytopeSigned d x i=crossPolytopeSigned d y i := by
    have hh := congrArg (fun z : EuclideanSphereModel d => z.1 i) h
    change ‖crossPolytopeSigned d x‖⁻¹ * crossPolytopeSigned d x i=
      ‖crossPolytopeSigned d y‖⁻¹ * crossPolytopeSigned d y i at hh
    rw [he] at hh
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (crossPolytopeSigned_ne_zero d y))) hh
  apply Subtype.ext
  apply StdSimplex.ext
  ext p
  rcases p with ⟨i,b⟩
  cases b
  · exact (crossPolytopeSigned_neg d x i).symm.trans
      ((congrArg (fun r : ℝ => max (-r) 0) (hcoord i)).trans (crossPolytopeSigned_neg d y i))
  · exact (crossPolytopeSigned_pos d x i).symm.trans
      ((congrArg (fun r : ℝ => max r 0) (hcoord i)).trans (crossPolytopeSigned_pos d y i))

theorem positiveParts_add_abs (r : ℝ) : max r 0+max (-r) 0=|r| := by
  by_cases h : 0≤r
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
  · have h' : r≤0 := le_of_not_ge h
    simp [max_eq_right h',max_eq_left (neg_nonneg.mpr h'),abs_of_nonpos h']

theorem positiveParts_sub_self (r : ℝ) : max r 0-max (-r) 0=r := by
  by_cases h : 0≤r
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · have h' : r≤0 := le_of_not_ge h
    simp [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]

noncomputable def sphereL1 (d : ℕ) (y : EuclideanSphereModel d) : ℝ := ∑ i,|y.1 i|

theorem sphereL1_pos (d : ℕ) (y : EuclideanSphereModel d) : 0<sphereL1 d y := by
  have hn : 0≤sphereL1 d y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hne : sphereL1 d y≠0 := by
    intro h
    have hz : ∀ i,y.1 i=0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (y.1 i))).mp h
      intro i
      exact abs_eq_zero.mp (hh i (Finset.mem_univ i))
    have hy0 : y.1=0 := by ext i;exact hz i
    have hnorm : ‖y.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using y.2
    rw [hy0,norm_zero] at hnorm
    norm_num at hnorm
  exact lt_of_le_of_ne hn hne.symm

/-- Positive and negative parts, normalized by l1 mass, give genuine simplex
weights for every point of the actual Euclidean sphere. -/
noncomputable def sphereCrossSimplex (d : ℕ) (y : EuclideanSphereModel d) :
    StdSimplex ℝ (Fin (d+1) × Bool) := by
  classical
  let w : Fin (d+1) × Bool → ℝ := fun p =>
    if p.2 then max (y.1 p.1) 0/sphereL1 d y else max (-(y.1 p.1)) 0/sphereL1 d y
  refine ⟨Finsupp.equivFunOnFinite.symm w,?_,?_⟩
  · rintro ⟨i,b⟩
    cases b <;> exact div_nonneg (le_max_right _ _) (sphereL1_pos d y).le
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ p,w p)=1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,w,Bool.false_eq_true,ite_false,ite_true]
    simp_rw [← add_div,positiveParts_add_abs]
    rw [← Finset.sum_div]
    exact div_self (sphereL1_pos d y).ne'

@[simp] theorem sphereCrossSimplex_weights (d : ℕ) (y : EuclideanSphereModel d)
    (i : Fin (d+1)) (b : Bool) :
    (sphereCrossSimplex d y).weights (i,b)=
      if b then max (y.1 i) 0/sphereL1 d y else max (-(y.1 i)) 0/sphereL1 d y := rfl

noncomputable def crossPolytopeSourceOfSphere (d : ℕ) (y : EuclideanSphereModel d) :
    CrossPolytopeRealization d := by
  refine ⟨sphereCrossSimplex d y,(crossPolytope_face_iff d _).mpr ⟨(sphereCrossSimplex d y).support_weights_nonempty,?_⟩⟩
  intro i ⟨ht,hf⟩
  have ht' := Finsupp.mem_support_iff.mp ht
  have hf' := Finsupp.mem_support_iff.mp hf
  by_cases hy : 0≤y.1 i
  · exact hf' (by simp [sphereCrossSimplex_weights,max_eq_right (neg_nonpos.mpr hy)])
  · exact ht' (by simp [sphereCrossSimplex_weights,max_eq_right (le_of_not_ge hy)])

theorem crossPolytopeSigned_sourceOfSphere (d : ℕ) (y : EuclideanSphereModel d) :
    crossPolytopeSigned d (crossPolytopeSourceOfSphere d y)=(sphereL1 d y)⁻¹ • y.1 := by
  ext i
  change max (y.1 i) 0/sphereL1 d y-max (-(y.1 i)) 0/sphereL1 d y=(sphereL1 d y)⁻¹*y.1 i
  rw [← sub_div,positiveParts_sub_self]
  exact div_eq_inv_mul _ _

/-- The explicit positive/negative weights reconstruct every sphere point. -/
theorem crossPolytopeSphereMap_surjective (d : ℕ) : Function.Surjective (crossPolytopeSphereMap d) := by
  intro y
  refine ⟨crossPolytopeSourceOfSphere d y,?_⟩
  have hy : ‖y.1‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using y.2
  have hn : ‖crossPolytopeSigned d (crossPolytopeSourceOfSphere d y)‖=(sphereL1 d y)⁻¹ := by
    rw [crossPolytopeSigned_sourceOfSphere,norm_smul,norm_inv,Real.norm_eq_abs,
      abs_of_nonneg (sphereL1_pos d y).le,hy,mul_one]
  apply Subtype.ext
  change ‖crossPolytopeSigned d (crossPolytopeSourceOfSphere d y)‖⁻¹ •
    crossPolytopeSigned d (crossPolytopeSourceOfSphere d y)=y.1
  rw [hn,crossPolytopeSigned_sourceOfSphere,inv_inv,smul_smul,
    mul_inv_cancel₀ (sphereL1_pos d y).ne',one_smul]

/-- Actual homeomorphism from the cross-polytope clique realization to the
standard Euclidean sphere, proved through normalized signed coordinates. -/
noncomputable def crossPolytopeSphereHomeomorph (d : ℕ) : CrossPolytopeRealization d ≃ₜ EuclideanSphereModel d :=
  (Equiv.ofBijective (crossPolytopeSphereMap d)
    ⟨crossPolytopeSphereMap_injective d,crossPolytopeSphereMap_surjective d⟩).toHomeomorphOfContinuousClosed
      (crossPolytopeSphereMap d).continuous (crossPolytopeSphereMap d).continuous.isClosedMap

end DaisyRips
