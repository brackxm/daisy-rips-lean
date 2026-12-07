/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.GInvariant
import DaisyRips.Topology.ConvexIndicatorRelations
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Sort

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

/-- The incidence vector of a basis. -/
def matroidBasisVector {α : Type*} (B : Finset α) : α → ℝ :=
  fun a => if a ∈ B then 1 else 0

/-- The matroid base polytope is the convex hull of its basis incidence vectors. -/
def matroidBasePolytope {α : Type*} (M : Matroid α) : Set (α → ℝ) :=
  convexHull ℝ (matroidBasisVector '' {B : Finset α | M.IsBase (B : Set α)})

theorem matroidBasePolytope_isCompact {α : Type*} [Fintype α] (M : Matroid α) :
    IsCompact (matroidBasePolytope M) := by
  apply Set.Finite.isCompact_convexHull
  exact (Set.toFinite _).image _

theorem matroidBasePolytope_convex {α : Type*} (M : Matroid α) :
    Convex ℝ (matroidBasePolytope M) := convex_convexHull _ _

/-- A signed relation of matroid base-polytope indicators, evaluated pointwise. -/
def MatroidBasePolytopeRelation {ι α : Type*} (s : Finset ι) (w : ι → ℤ)
    (M : ι → Matroid α) : Prop :=
  ∀ x : α → ℝ, (∑ i ∈ s, if x ∈ matroidBasePolytope (M i) then w i else 0) = 0

private def rankHalfspace {α : Type*} (A : Finset α) (p : ℕ) : Set (α → ℝ) :=
  {x | (p : ℝ) ≤ ∑ a ∈ A, x a}

private theorem rankHalfspace_isClosed {α : Type*} (A : Finset α) (p : ℕ) :
    IsClosed (rankHalfspace A p) :=
  isClosed_le continuous_const (continuous_finsetSum _ fun a _ => continuous_apply a)

private theorem rankHalfspace_convex {α : Type*} (A : Finset α) (p : ℕ) :
    Convex ℝ (rankHalfspace A p) := by
  let f : (α → ℝ) →ₗ[ℝ] ℝ := ∑ a ∈ A, LinearMap.proj a
  have he : rankHalfspace A p = f ⁻¹' Set.Ici (p : ℝ) := by
    ext x
    simp [rankHalfspace, f]
  rw [he]
  exact (convex_Ici _).linear_preimage f

private theorem sum_basisVector {α : Type*} (A B : Finset α) :
    (∑ a ∈ A, matroidBasisVector B a) = ((B ∩ A).card : ℝ) := by
  simp only [matroidBasisVector]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have he : A.filter (· ∈ B) = B ∩ A := by
    ext a
    simp [and_comm]
  rw [he]

private theorem matroidBasePolytope_coordinateSum_le_rank {α : Type*} [Fintype α]
    (M : Matroid α) (A : Finset α) :
    matroidBasePolytope M ⊆ {x | ∑ a ∈ A, x a ≤ (matroidFinsetRank M A : ℝ)} := by
  apply convexHull_min
  · rintro _ ⟨B, hB, rfl⟩
    change M.IsBase (B : Set α) at hB
    change (∑ a ∈ A, matroidBasisVector B a) ≤ _
    rw [sum_basisVector]
    have hI : M.Indep (↑(B ∩ A) : Set α) :=
      hB.indep.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
    have hle := M.eRk_mono (Finset.coe_subset.mpr (Finset.inter_subset_right (s₁ := B) (s₂ := A)))
    have hfin := ((M.eRank_ne_top_iff).mpr inferInstance : M.eRank ≠ ⊤)
    have hr := ENat.toNat_le_toNat hle (ne_top_of_le_ne_top hfin (M.eRk_le_eRank _))
    change matroidFinsetRank M (B ∩ A) ≤ matroidFinsetRank M A at hr
    rw [(matroidFinsetRank_eq_card_iff M _).mpr hI] at hr
    exact_mod_cast hr
  · let f : (α → ℝ) →ₗ[ℝ] ℝ := ∑ a ∈ A, LinearMap.proj a
    have he : {x : α → ℝ | ∑ a ∈ A, x a ≤ (matroidFinsetRank M A : ℝ)} =
        f ⁻¹' Set.Iic (matroidFinsetRank M A : ℝ) := by
      ext x
      simp [f]
    rw [he]
    exact (convex_Iic _).linear_preimage f

private theorem matroidRankChain_ge_iff_polytope_inter_nonempty
    {α : Type*} [Fintype α] {k : ℕ} (M : Matroid α) {A : Fin k → Finset α}
    (hA : Monotone A) (hE : ∀ j, (A j : Set α) ⊆ M.E) (p : Fin k → ℕ) :
    (matroidBasePolytope M ∩ ⋂ j, rankHalfspace (A j) (p j)).Nonempty ↔
      ∀ j, p j ≤ matroidFinsetRank M (A j) := by
  constructor
  · rintro ⟨x, hx, hp⟩ j
    have hu := matroidBasePolytope_coordinateSum_le_rank M (A j) hx
    have hl := Set.mem_iInter.mp hp j
    change (p j : ℝ) ≤ ∑ a ∈ A j, x a at hl
    exact_mod_cast hl.trans hu
  · intro hp
    let X (j : ℕ) : Set α := if hj : j < k then (A ⟨j, hj⟩ : Set α) else M.E
    have hX : Monotone X := by
      intro i j hij
      by_cases hj : j < k
      · have hi := hij.trans_lt hj
        simpa only [X, dite_eq_left hi, dite_eq_left hj] using
          Finset.coe_subset.mpr (hA (show (⟨i, hi⟩ : Fin k) ≤ ⟨j, hj⟩ from hij))
      · by_cases hi : i < k
        · simpa only [X, dite_eq_left hi, dite_eq_right hj] using hE ⟨i, hi⟩
        · simp only [X, dite_eq_right hi, dite_eq_right hj, Set.Subset.rfl]
    have hk : X k = M.E := dite_eq_right (lt_irrefl k)
    obtain ⟨B, hB, hprefix⟩ :=
      matroid_exists_isBasis_inter_prefix_chain M X hX k hk.subset
    have hBase : M.IsBase (B.toFinset : Set α) := by
      simpa only [hk, Set.coe_toFinset, Matroid.isBasis_ground_iff] using hB
    refine ⟨matroidBasisVector B.toFinset, subset_convexHull ℝ _ ⟨_, hBase, rfl⟩, ?_⟩
    rw [Set.mem_iInter]
    intro j
    have h := hprefix j.val j.isLt.le
    have hj : X j.val = (A j : Set α) := dite_eq_left j.isLt
    rw [hj] at h
    have hcard : (B.toFinset ∩ A j).card = matroidFinsetRank M (A j) := by
      change _ = (M.eRk (A j : Set α)).toNat
      rw [h.eRk_eq_encard, ← Set.coe_toFinset B, ← Finset.coe_inter,
        Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast, Finset.toFinset_coe]
    change (p j : ℝ) ≤ ∑ a ∈ A j, matroidBasisVector B.toFinset a
    rw [sum_basisVector, hcard]
    exact_mod_cast hp j

/-- The basis polytope lies in the fixed-sum hyperplane on the actual ground. -/
theorem matroidBasePolytope_sum_ground {α : Type*} [Fintype α] (M : Matroid α)
    {x : α → ℝ} (hx : x ∈ matroidBasePolytope M) :
    (∑ a ∈ M.E.toFinset, x a) = (M.eRank.toNat : ℝ) := by
  let L : (α → ℝ) →ₗ[ℝ] ℝ := ∑ a ∈ M.E.toFinset, LinearMap.proj a
  have h : matroidBasePolytope M ⊆ L ⁻¹' {(M.eRank.toNat : ℝ)} := by
    apply convexHull_min
    · rintro _ ⟨B, hB, rfl⟩
      change M.IsBase (B : Set α) at hB
      have hBE : B ⊆ M.E.toFinset := by
        intro a ha
        exact Set.mem_toFinset.mpr (hB.subset_ground ha)
      have hr := congrArg ENat.toNat hB.encard_eq_eRank
      rw [Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast] at hr
      simp only [Set.mem_preimage, Set.mem_singleton_iff, L, LinearMap.sum_apply, LinearMap.proj_apply,
        sum_basisVector, Finset.inter_eq_left.mpr hBE, hr]
    · exact (convex_singleton _).linear_preimage L
  simpa [L] using h hx

/-- All coordinates outside the actual ground vanish on the basis polytope. -/
theorem matroidBasePolytope_eq_zero_off_ground {α : Type*} (M : Matroid α)
    {x : α → ℝ} (hx : x ∈ matroidBasePolytope M) {a : α} (ha : a ∉ M.E) : x a = 0 := by
  have h : matroidBasePolytope M ⊆ (LinearMap.proj a : (α → ℝ) →ₗ[ℝ] ℝ) ⁻¹' {0} := by
    apply convexHull_min
    · rintro _ ⟨B, hB, rfl⟩
      change M.IsBase (B : Set α) at hB
      have hna : a ∉ B := fun hab => ha (hB.subset_ground hab)
      simp [matroidBasisVector, hna]
    · exact (convex_singleton _).linear_preimage _
  exact h hx

private theorem sum_mul_nonpos_of_pos_thresholds {α : Type*} (s : Finset α)
    (w z : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hz : ∀ t : ℝ, 0 < t → (∑ a ∈ s.filter (fun a => t ≤ w a), z a) ≤ 0) :
    (∑ a ∈ s, w a * z a) ≤ 0 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    let P := s.filter (fun i => 0 < w i)
    have hP : (∑ i ∈ s, w i * z i) = ∑ i ∈ P, w i * z i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      have hwi : ¬ 0 < w i := fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩)
      simp [le_antisymm (not_lt.mp hwi) (hw i hi)]
    rw [hP]
    by_cases h : P.Nonempty
    · obtain ⟨a, ha, hmin⟩ := P.exists_min_image w h
      have hpos : 0 < w a := (Finset.mem_filter.mp ha).2
      have hcut : s.filter (fun i => w a ≤ w i) = P := by
        ext i
        simp only [P, Finset.mem_filter]
        exact ⟨fun ⟨hi, he⟩ => ⟨hi, hpos.trans_le he⟩,
          fun ⟨hi, he⟩ => ⟨hi, hmin i (Finset.mem_filter.mpr ⟨hi, he⟩)⟩⟩
      have hsum : (∑ i ∈ P, z i) ≤ 0 := by simpa only [hcut] using hz (w a) hpos
      let v (i : α) := w i - w a
      have hlt : P.erase a ⊂ s :=
        (Finset.erase_ssubset ha).trans_subset (Finset.filter_subset _ _)
      have hv : (∑ i ∈ P.erase a, v i * z i) ≤ 0 := by
        apply ih _ hlt v (fun i hi => sub_nonneg.mpr (hmin i (Finset.mem_erase.mp hi).2))
        intro t ht
        have hEq : (P.erase a).filter (fun i => t ≤ v i) = s.filter (fun i => t + w a ≤ w i) := by
          ext i
          simp only [P, v, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hi, _⟩, hti⟩
            exact ⟨hi, by linarith⟩
          · rintro ⟨hi, hiw⟩
            refine ⟨⟨?_, hi, by linarith⟩, by linarith⟩
            rintro rfl
            linarith
        rw [hEq]
        exact hz _ (add_pos ht hpos)
      have he : (∑ i ∈ P.erase a, v i * z i) = ∑ i ∈ P, v i * z i := by
        apply Finset.sum_subset (Finset.erase_subset _ _)
        intro i hi hni
        have hia : i = a := by simpa [hi] using hni
        subst i
        simp [v]
      rw [he] at hv
      have hdecomp : (∑ i ∈ P, w i * z i) =
          w a * (∑ i ∈ P, z i) + ∑ i ∈ P, v i * z i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [v]
        ring
      rw [hdecomp]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le hsum) hv
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem sum_mul_nonpos_of_thresholds {α : Type*} (s : Finset α)
    (w z : α → ℝ) (hzero : (∑ a ∈ s, z a) = 0)
    (hz : ∀ t : ℝ, (∑ a ∈ s.filter (fun a => t ≤ w a), z a) ≤ 0) :
    (∑ a ∈ s, w a * z a) ≤ 0 := by
  by_cases hs : s.Nonempty
  · obtain ⟨a, _, hmin⟩ := s.exists_min_image w hs
    let v (i : α) := w i - w a
    have hv := sum_mul_nonpos_of_pos_thresholds s v z
      (fun i hi => sub_nonneg.mpr (hmin i hi)) (fun t _ => by
        simpa only [v, le_sub_iff_add_le] using hz (t + w a))
    simpa only [v, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero,
      sub_zero] using hv
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- A point belongs to the matroid base polytope exactly when it is supported
on the ground, has the correct total, and satisfies all subset rank inequalities. -/
theorem mem_matroidBasePolytope_iff {α : Type*} [Fintype α] (M : Matroid α) (x : α → ℝ) :
    x ∈ matroidBasePolytope M ↔
      (∀ a ∉ M.E, x a = 0) ∧ (∑ a ∈ M.E.toFinset, x a) = (M.eRank.toNat : ℝ) ∧
        ∀ S ⊆ M.E.toFinset, (∑ a ∈ S, x a) ≤ (matroidFinsetRank M S : ℝ) := by
  refine ⟨fun hx => ⟨fun _ ha => matroidBasePolytope_eq_zero_off_ground M hx ha,
    matroidBasePolytope_sum_ground M hx, fun S _ => matroidBasePolytope_coordinateSum_le_rank M S hx⟩, ?_⟩
  rintro ⟨hx0, hsum, hxrank⟩
  by_contra hn
  obtain ⟨L, u, hLu, hux⟩ := geometric_hahn_banach_closed_point
    (matroidBasePolytope_convex M) (matroidBasePolytope_isCompact M).isClosed hn
  let E := M.E.toFinset
  let w (a : α) := L (Pi.single a (1 : ℝ))
  have hL (v : α → ℝ) (hv : ∀ a ∉ M.E, v a = 0) :
      L v = ∑ a ∈ E, w a * v a := by
    have he : (∑ a ∈ E, Pi.single a (v a)) = v := by
      calc
        _ = ∑ a, Pi.single a (v a) := Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => by
          rw [hv a (fun h => ha (Set.mem_toFinset.mpr h)), Pi.single_zero])
        _ = v := by
          ext a
          simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
    calc
      L v = L (∑ a ∈ E, Pi.single a (v a)) := congrArg L he.symm
      _ = ∑ a ∈ E, w a * v a := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        have ha : Pi.single a (v a) = v a • Pi.single a (1 : ℝ) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        simp only [ha, map_smul, smul_eq_mul, w, mul_comm]
  let W := E.image (-w ·)
  let A (i : Fin W.card) : Finset α :=
    E.filter fun a => -w a ≤ (W.orderIsoOfFin rfl i : ℝ)
  have hm : Monotone A := by
    intro i j hij a ha
    obtain ⟨haE, haW⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haE, haW.trans ((W.orderIsoOfFin rfl).monotone hij)⟩
  have hsub (i : Fin W.card) : A i ⊆ E := Finset.filter_subset _ _
  have hground (i : Fin W.card) : (A i : Set α) ⊆ M.E := by
    rw [← Set.coe_toFinset M.E]
    exact Finset.coe_subset.mpr (hsub i)
  obtain ⟨y, hy, hY⟩ :=
    (matroidRankChain_ge_iff_polytope_inter_nonempty M hm hground (fun i => matroidFinsetRank M (A i))).mpr
      (fun _ => le_rfl)
  let z (a : α) := x a - y a
  have hz0 : (∑ a ∈ E, z a) = 0 := by
    simp only [z, Finset.sum_sub_distrib, hsum, matroidBasePolytope_sum_ground M hy, sub_self, E]
  have hzA (i : Fin W.card) : (∑ a ∈ A i, z a) ≤ 0 := by
    have hh := Set.mem_iInter.mp hY i
    change (matroidFinsetRank M (A i) : ℝ) ≤ ∑ a ∈ A i, y a at hh
    simpa only [z, Finset.sum_sub_distrib] using sub_nonpos.mpr ((hxrank _ (hsub i)).trans hh)
  have hthreshold (t : ℝ) : (∑ a ∈ E.filter (fun a => t ≤ w a), z a) ≤ 0 := by
    let S := E.filter (fun a => t ≤ w a)
    change (∑ a ∈ S, z a) ≤ 0
    by_cases hs : S.Nonempty
    · obtain ⟨a₀, ha₀, hm₀⟩ := S.exists_min_image w hs
      obtain ⟨haE, haW⟩ := Finset.mem_filter.mp ha₀
      let ω : W := ⟨-w a₀, Finset.mem_image_of_mem _ haE⟩
      obtain ⟨i, hi⟩ := (W.orderIsoOfFin rfl).surjective ω
      have hA : A i = S := by
        ext a
        simp only [A, hi, S, ω, Finset.mem_filter, neg_le_neg_iff]
        exact ⟨fun ⟨ha, he⟩ => ⟨ha, haW.trans he⟩,
          fun ⟨ha, he⟩ => ⟨ha, hm₀ a (Finset.mem_filter.mpr ⟨ha, he⟩)⟩⟩
      simpa only [hA] using hzA i
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  have hcompare := sum_mul_nonpos_of_thresholds E w z hz0 hthreshold
  have hy0 : ∀ a ∉ M.E, y a = 0 := fun _ ha => matroidBasePolytope_eq_zero_off_ground M hy ha
  have hle : L x ≤ L y := by
    rw [hL x hx0, hL y hy0]
    apply sub_nonpos.mp
    simpa only [z, mul_sub, Finset.sum_sub_distrib] using hcompare
  exact (not_lt_of_ge hle) ((hLu y hy).trans hux)

private theorem matroidRankChain_ge_relation {ι α : Type*} [Fintype α] {k : ℕ}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    {A : Fin k → Finset α} (hA : Monotone A) (hE : ∀ i j, (A j : Set α) ⊆ (M i).E)
    (p : Fin k → ℕ) :
    (∑ i ∈ s, if ∀ j, p j ≤ matroidFinsetRank (M i) (A j) then w i else 0) = 0 := by
  let H := ⋂ j, rankHalfspace (A j) (p j)
  let C (i : ι) := matroidBasePolytope (M i) ∩ H
  have hc : ∀ i, IsCompact (C i) := fun i =>
    (matroidBasePolytope_isCompact (M i)).inter_right
      (isClosed_iInter fun j => rankHalfspace_isClosed (A j) (p j))
  have hv : ∀ i, Convex ℝ (C i) := fun i =>
    (matroidBasePolytope_convex (M i)).inter
      (convex_iInter fun j => rankHalfspace_convex (A j) (p j))
  have hz : ∀ x, (∑ i ∈ s, @ite ℤ (x ∈ C i) (Classical.propDecidable _) (w i) 0) = 0 := by
    intro x
    by_cases hx : x ∈ H
    · simpa only [C, Set.mem_inter_iff, hx, and_true] using h x
    · simp [C, hx]
  have hC (i : ι) : (C i).Nonempty ↔ ∀ j, p j ≤ matroidFinsetRank (M i) (A j) :=
    matroidRankChain_ge_iff_polytope_inter_nonempty _ hA (hE i) p
  simpa only [hC] using sum_nonempty_compact_convex_eq_zero s w C hc hv hz

/-- Starting with lower bounds in every coordinate, replace them with equalities
one coordinate at a time by subtracting the threshold raised by one. -/
private theorem sum_rankVector_eq_of_ge {ι κ : Type*} [Fintype κ]
    (s : Finset ι) (w : ι → ℤ) (r : ι → κ → ℕ)
    (h : ∀ p : κ → ℕ, (∑ i ∈ s, if ∀ j, p j ≤ r i j then w i else 0) = 0)
    (p : κ → ℕ) :
    (∑ i ∈ s, if r i = p then w i else 0) = 0 := by
  let good (u : Finset κ) (p : κ → ℕ) (i : ι) :=
    ∀ j, p j ≤ r i j ∧ (j ∈ u → r i j = p j)
  have hz (u : Finset κ) (p : κ → ℕ) : (∑ i ∈ s, if good u p i then w i else 0) = 0 := by
    induction u using Finset.induction_on generalizing p with
    | empty => simpa [good] using h p
    | @insert j u hj ih =>
      let q := Function.update p j (p j + 1)
      have hd (i : ι) : good (insert j u) p i ↔ good u p i ∧ r i j = p j := by
        constructor
        · intro hi
          exact ⟨fun l => ⟨(hi l).1, fun hl => (hi l).2 (Finset.mem_insert_of_mem hl)⟩,
            (hi j).2 (Finset.mem_insert_self _ _)⟩
        · rintro ⟨hi, he⟩ l
          refine ⟨(hi l).1, ?_⟩
          simp only [Finset.mem_insert]
          rintro (rfl | hl)
          · exact he
          · exact (hi l).2 hl
      have hq (i : ι) : good u q i ↔ good u p i ∧ p j + 1 ≤ r i j := by
        constructor
        · intro hi
          have h' : p j + 1 ≤ r i j := by simpa [q] using (hi j).1
          refine ⟨fun l => ?_, h'⟩
          by_cases hl : l = j
          · subst l
            exact ⟨(Nat.le_succ _).trans h', fun hm => (hj hm).elim⟩
          · simpa [q, Function.update_of_ne hl] using hi l
        · rintro ⟨hi, h'⟩ l
          by_cases hl : l = j
          · subst l
            simpa [q, hj] using h'
          · simpa [q, Function.update_of_ne hl] using hi l
      have hp (i : ι) : (if good (insert j u) p i then w i else 0) =
          (if good u p i then w i else 0) - (if good u q i then w i else 0) := by
        simp only [hd, hq]
        by_cases hi : good u p i
        · have hl := (hi j).1
          simp only [hi, true_and, ite_true]
          split_ifs <;> omega
        · simp [hi]
      simp only [hp, Finset.sum_sub_distrib, ih, sub_zero]
  have he (i : ι) : good Finset.univ p i ↔ r i = p := by
    constructor
    · intro hi
      exact funext fun j => (hi j).2 (Finset.mem_univ _)
    · intro hi
      simp [good, hi]
  simpa only [he] using hz Finset.univ p

/-- The indicator of any prescribed rank vector on a weak chain is valuative. -/
theorem matroidRankChain_eq_relation {ι α : Type*} [Fintype α] {k : ℕ}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    {A : Fin k → Finset α} (hA : Monotone A) (hE : ∀ i j, (A j : Set α) ⊆ (M i).E)
    (p : Fin k → ℕ) :
    (∑ i ∈ s, if (fun j => matroidFinsetRank (M i) (A j)) = p then w i else 0) = 0 :=
  sum_rankVector_eq_of_ge s w (fun i j => matroidFinsetRank (M i) (A j))
    (fun q => by
      convert matroidRankChain_ge_relation s w M h hA hE q using 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ∀ j, q j ≤ matroidFinsetRank (M i) (A j) <;> simp only [hi, ite_false]) p

/-- For any nested pair, the indicator of prescribed exact ranks is valuative. -/
theorem matroidRankPair_eq_relation {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    {A B : Finset α} (hAB : A ⊆ B) (hBE : ∀ i, (B : Set α) ⊆ (M i).E) (p q : ℕ) :
    (∑ i ∈ s, if matroidFinsetRank (M i) A = p ∧ matroidFinsetRank (M i) B = q
      then w i else 0) = 0 := by
  let X : Fin 2 → Finset α := ![A, B]
  have hX : Monotone X := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hAB | exact le_rfl | contradiction
  have hE (i) (j : Fin 2) : (X j : Set α) ⊆ (M i).E := by
    fin_cases j
    · exact (Finset.coe_subset.mpr hAB).trans (hBE i)
    · exact hBE i
  have he (i : ι) : (fun j => matroidFinsetRank (M i) (X j)) = ![p, q] ↔
      matroidFinsetRank (M i) A = p ∧ matroidFinsetRank (M i) B = q := by
    rw [funext_iff, Fin.forall_fin_two]
    rfl
  simpa only [he] using matroidRankChain_eq_relation s w M h hX hE ![p, q]

private theorem matroidRankChain_score_relation {ι α V : Type*} [Fintype α]
    [AddCommGroup V] {k : ℕ}
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    {A : Fin k → Finset α} (hA : Monotone A) (hE : ∀ i j, (A j : Set α) ⊆ (M i).E)
    (f : (Fin k → ℕ) → V) :
    (∑ i ∈ s, w i • f (fun j => matroidFinsetRank (M i) (A j))) = 0 := by
  let g (i : ι) (j : Fin k) := matroidFinsetRank (M i) (A j)
  have hg : ∀ i ∈ s, g i ∈ s.image g := fun i hi => Finset.mem_image_of_mem _ hi
  change (∑ i ∈ s, w i • f (g i)) = 0
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  apply Finset.sum_eq_zero
  intro p _
  have hw : (∑ i ∈ s.filter (fun i => g i = p), w i) = 0 := by
    simpa only [Finset.sum_filter, g] using matroidRankChain_eq_relation s w M h hA hE p
  calc
    _ = (∑ i ∈ s.filter (fun i => g i = p), w i) • f p := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = 0 := by rw [hw, zero_smul]

private theorem coe_subset_ground_of_subset {ι α : Type*} [Fintype α]
    (M : ι → Matroid α) {E B : Finset α} (hE : ∀ i, (M i).E.toFinset = E) (hBE : B ⊆ E) :
    ∀ i, (B : Set α) ⊆ (M i).E := by
  intro i
  rw [← Set.coe_toFinset ((M i).E), hE i]
  exact Finset.coe_subset.mpr hBE

/-- All chain Whitney polynomials are valuative on a fixed ground and rank. -/
theorem matroidChainWhitney_valuative {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r k : ℕ) (hE : ∀ i, (M i).E.toFinset = E)
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • matroidChainWhitney (M i) k) = 0 := by
  let S : Finset (Fin k → Finset α) :=
    Finset.univ.filter fun A => Monotone A ∧ ∀ j, A j ⊆ E
  have hc (i : ι) : matroidWeakChains (M i) k = S := by simp [matroidWeakChains, S, hE i]
  simp_rw [matroidChainWhitney, hc, hr, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro A hA
  obtain ⟨hm, hsub⟩ := (Finset.mem_filter.mp hA).2
  let f (p : Fin k → ℕ) : MvPolynomial (Fin k × Bool) ℤ :=
    ∏ j, MvPolynomial.X (j, false) ^ (r - p j) *
      MvPolynomial.X (j, true) ^ ((A j).card - p j)
  exact matroidRankChain_score_relation s w M h hm
    (fun i j => coe_subset_ground_of_subset M hE (hsub j) i) f

/-- All chain Tutte polynomials are valuative on a fixed ground and rank. -/
theorem matroidChainTutte_valuative {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r k : ℕ) (hE : ∀ i, (M i).E.toFinset = E)
    (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • matroidChainTutte (M i) k) = 0 := by
  let shift : MvPolynomial (Fin k × Bool) ℤ →+* MvPolynomial (Fin k × Bool) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun x => MvPolynomial.X x - 1)
  have hv := congrArg shift (matroidChainWhitney_valuative s w M h E r k hE hr)
  simpa only [map_sum, map_zsmul, map_zero, shift, matroidChainTutte] using hv

/-- On a fixed ground set and rank, the second chain Whitney polynomial
respects every signed relation of matroid base-polytope indicators. -/
theorem matroidSecondChainWhitney_valuative {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E.toFinset = E) (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • matroidSecondChainWhitney (M i)) = 0 := by
  have hv := congrArg (MvPolynomial.rename matroidSecondChainVariable)
    (matroidChainWhitney_valuative s w M h E r 2 hE hr)
  simpa only [map_sum, map_zsmul, map_zero, matroidChainWhitney_two_rename] using hv

/-- Derksen's invariant is valuative over integer coefficients on a fixed ground. -/
theorem matroidGInvariant_valuative {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (hE : ∀ i, (M i).E.toFinset = E) :
    (∑ i ∈ s, w i • Finsupp.mapRange (Nat.cast : ℕ → ℤ) (by simp) (matroidGInvariant (M i))) =
      0 := by
  have hG (i : ι) :
      Finsupp.mapRange (Nat.cast : ℕ → ℤ) (by simp) (matroidGInvariant (M i)) =
        ∑ l ∈ groundOrderings E, Finsupp.single (matroidRankSequence (M i) l) (1 : ℤ) := by
    ext u
    simp only [matroidGInvariant, hE i, Finsupp.mapRange_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro l _
    split <;> simp_all
  simp_rw [hG, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l hl
  let A (j : Fin (l.length + 1)) := matroidOrderingPrefix l j.val
  have hm : Monotone A := fun _ _ hab => matroidOrderingPrefix_subset l hab
  have hsub (j) : A j ⊆ E := by
    rw [← (mem_groundOrderings.mp hl).2]
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha))
  let f (p : Fin (l.length + 1) → ℕ) : List ℕ →₀ ℤ :=
    Finsupp.single (List.ofFn fun j : Fin l.length => p j.succ - p j.castSucc) 1
  have hseq (i : ι) :
      (List.ofFn fun j : Fin l.length =>
        matroidFinsetRank (M i) (A j.succ) - matroidFinsetRank (M i) (A j.castSucc)) =
        matroidRankSequence (M i) l := by
    apply List.ext_getElem
    · simp [matroidRankSequence_length]
    · intros
      simp [matroidRankSequence, A]
  simpa only [f, hseq] using
    matroidRankChain_score_relation s w M h hm (fun i j =>
      coe_subset_ground_of_subset M hE (hsub j) i) f

/-- The circuit polynomial is valuative over integer coefficients. -/
theorem matroidCircuitPolynomial_valuative {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E.toFinset = E) (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • (matroidCircuitPolynomial (M i)).map (Nat.castRingHom ℤ)) = 0 := by
  have hc := congrArg (matroidCircuitPolynomialFromSecondChainWhitney r)
    (matroidSecondChainWhitney_valuative s w M h E r hE hr)
  have hi (i : ι) :
      matroidCircuitPolynomialFromSecondChainWhitney r (matroidSecondChainWhitney (M i)) =
        (matroidCircuitPolynomial (M i)).map (Nat.castRingHom ℤ) := by
    rw [← hr i, matroidCircuitPolynomialFromSecondChainWhitney_apply]
  simpa only [map_zero, map_sum, map_zsmul, hi] using hc

private theorem faceSizeSphereCount_eq_sum_ground {α : Type*} [Fintype α] [LinearOrder α]
    (M : Matroid α) (E : Finset α) (hE : M.E.toFinset = E) :
    faceSizeSphereCount (matroidIndependenceFamily M) =
      ∑ A ∈ E.powerset, if matroidFinsetRank M A = A.card
        then A.card.choose 3 + (A.card - 1).choose 3 else 0 := by
  rw [faceSizeSphereCount, ← Finset.sum_filter]
  congr 1
  ext A
  simp only [Set.mem_toFinset, mem_matroidIndependenceFamily, Finset.mem_filter, Finset.mem_powerset,
    matroidFinsetRank_eq_card_iff]
  exact ⟨fun h => ⟨by
    rw [← hE, ← Finset.coe_subset, Set.coe_toFinset]
    exact h.subset_ground, h⟩, And.right⟩

private theorem matroidFaceSizeSphereCount_valuative {ι α : Type*} [Fintype α] [LinearOrder α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (hE : ∀ i, (M i).E.toFinset = E) :
    (∑ i ∈ s, w i • (faceSizeSphereCount (matroidIndependenceFamily (M i)) : ℤ)) = 0 := by
  simp_rw [faceSizeSphereCount_eq_sum_ground _ E (hE _), Nat.cast_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro A hA
  let c : ℤ := ↑(A.card.choose 3 + (A.card - 1).choose 3 : ℕ)
  have hc (i : ι) :
      w i • ((if matroidFinsetRank (M i) A = A.card then
        A.card.choose 3 + (A.card - 1).choose 3 else 0 : ℕ) : ℤ) =
        (if matroidFinsetRank (M i) A = A.card then w i else 0) * c := by
    by_cases h : matroidFinsetRank (M i) A = A.card <;> simp [h, c]
  simp only [hc, ← Finset.sum_mul]
  have hv := matroidRankPair_eq_relation s w M h (show A ⊆ A from le_rfl)
    (coe_subset_ground_of_subset M hE (Finset.mem_powerset.mp hA)) A.card A.card
  rw [show (∑ i ∈ s, if matroidFinsetRank (M i) A = A.card then w i else 0) = 0 by
    simpa only [and_self] using hv, zero_mul]

/-- On a fixed ground set and rank, the scale-two sphere count is valuative. -/
theorem matroidSphereCount_valuative {ι α : Type*} [Fintype α] [LinearOrder α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (r : ℕ) (hE : ∀ i, (M i).E.toFinset = E) (hr : ∀ i, (M i).eRank.toNat = r) :
    (∑ i ∈ s, w i • (explicitGlobalSphereCount (matroidIndependenceFamily (M i)) : ℤ)) = 0 := by
  let f : Polynomial ℤ →ₗ[ℤ] ℤ := (Polynomial.lcoeff ℤ 3).comp (Polynomial.taylor 1)
  have hc := congrArg f (matroidCircuitPolynomial_valuative s w M h E r hE hr)
  simp only [map_zero, map_sum, map_zsmul] at hc
  have ht (P : Polynomial ℕ) :
      f (P.map (Nat.castRingHom ℤ)) = (((P.taylor 1).coeff 3 : ℕ) : ℤ) := by
    change ((P.map (Nat.castRingHom ℤ)).taylor 1).coeff 3 = _
    rw [← map_one (Nat.castRingHom ℤ), ← Polynomial.map_taylor, Polynomial.coeff_map]
    rfl
  simp only [ht] at hc
  simp_rw [matroidSphereCount_eq_faces_add_circuitTaylor, Nat.cast_add, smul_add, Finset.sum_add_distrib]
  rw [matroidFaceSizeSphereCount_valuative s w M h E hE, hc, add_zero]

end
end DaisyRips
