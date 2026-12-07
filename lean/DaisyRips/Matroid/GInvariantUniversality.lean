/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.PolytopeChainExpansion
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Universality of the matroid G-invariant

Average any relation of G-vectors over the relabelings of the ground set.
For each fixed ordering this gives a relation of rank-sequence indicators.
The chain expansion then promotes it to a relation of base-polytope
indicators. An isomorphism-invariant valuation respects that relation.
-/

open Finset
open scoped Classical Matroid

namespace DaisyRips

noncomputable section

universe u

private theorem sum_groundOrderings_map_perm {α V : Type*} [Fintype α] [AddCommMonoid V]
    (l : List α) (hl : l ∈ groundOrderings (Finset.univ : Finset α)) (f : List α → V) :
    (∑ σ : Equiv.Perm α, f (l.map σ)) = ∑ L ∈ groundOrderings (Finset.univ : Finset α), f L := by
  obtain ⟨hlnd, hlE⟩ := mem_groundOrderings.mp hl
  have hlall (a : α) : a ∈ l := List.mem_toFinset.mp (hlE ▸ Finset.mem_univ _)
  apply Finset.sum_bij (fun (σ : Equiv.Perm α) _ => l.map σ)
  · intro σ _
    refine mem_groundOrderings.mpr ⟨hlnd.map σ.injective, ?_⟩
    ext a
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨σ.symm a, hlall _, σ.apply_symm_apply a⟩)
  · intro σ _ τ _ h
    exact Equiv.ext fun a => List.map_inj_left.mp h a (hlall a)
  · intro L hL
    obtain ⟨hLnd, hLE⟩ := mem_groundOrderings.mp hL
    have hLall (a : α) : a ∈ L := List.mem_toFinset.mp (hLE ▸ Finset.mem_univ _)
    have hlen : l.length = L.length := by
      rw [← List.toFinset_card_of_nodup hlnd, ← List.toFinset_card_of_nodup hLnd, hlE, hLE]
    let e := List.Nodup.getEquivOfForallMemList l hlnd hlall
    let e' := List.Nodup.getEquivOfForallMemList L hLnd hLall
    let σ := e.symm.trans ((Fin.castOrderIso hlen).toEquiv.trans e')
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simpa only [List.length_map] using hlen
    · intro i hi hj
      have hi' : i < l.length := by simpa only [List.length_map] using hi
      simp only [List.getElem_map]
      change σ (e ⟨i, hi'⟩) = e' ⟨i, hj⟩
      simp [σ]
  · intros
    rfl

private theorem rankSequence_relabel {α : Type*} [Fintype α]
    (M : Matroid α) (hM : M.E.toFinset = Finset.univ) (σ : Equiv.Perm α)
    (l : List α) (hl : l ∈ groundOrderings (Finset.univ : Finset α)) :
    matroidRankSequence (M.mapEquiv σ.symm) l = matroidRankSequence M (l.map σ) := by
  have hE : (l.map σ).toFinset = M.E.toFinset := by
    rw [hM]
    ext a
    refine ⟨fun _ => Finset.mem_univ _, fun _ => List.mem_toFinset.mpr ?_⟩
    exact List.mem_map.mpr ⟨σ.symm a,
      List.mem_toFinset.mp ((mem_groundOrderings.mp hl).2 ▸ Finset.mem_univ _), σ.apply_symm_apply a⟩
  have h := matroidRankSequence_mapEmbedding M σ.symm.toEmbedding (l.map σ) hE
  have h' : (l.map σ).map σ.symm.toEmbedding = l := by
    rw [List.map_map]
    simp [Function.comp_def]
  rw [h'] at h
  exact h

private theorem sum_relabels_rankSequence {α : Type*} [Fintype α]
    (M : Matroid α) (hM : M.E.toFinset = Finset.univ) (l : List α)
    (hl : l ∈ groundOrderings (Finset.univ : Finset α)) (p : List ℕ) (w : ℤ) :
    (∑ σ : Equiv.Perm α, if matroidRankSequence (M.mapEquiv σ.symm) l = p then w else 0) =
      w * (matroidGInvariant M p : ℤ) := by
  simp_rw [fun σ : Equiv.Perm α => rankSequence_relabel M hM σ l hl]
  rw [sum_groundOrderings_map_perm l hl (fun L => if matroidRankSequence M L = p then w else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, matroidGInvariant_apply, hM, mul_comm]

/-- Every integer relation of G-vectors gives, after summing over the
relabelings, a relation of the actual base-polytope indicators. -/
theorem matroidBasePolytopeRelation_relabel_of_GInvariant {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (r : ℕ)
    (hE : ∀ i, (M i).E = Set.univ) (hr : ∀ i, (M i).eRank.toNat = r)
    (h : (∑ i ∈ s, w i • Finsupp.mapRange (Nat.cast : ℕ → ℤ) (by simp) (matroidGInvariant (M i))) =
      0) :
    MatroidBasePolytopeRelation (s ×ˢ (Finset.univ : Finset (Equiv.Perm α))) (fun p => w p.1)
      (fun p => (M p.1).mapEquiv p.2.symm) := by
  apply matroidBasePolytopeRelation_of_rankSequences _ _ _ Finset.univ r
  · intro p
    have he : ((M p.1).mapEquiv p.2.symm).E = Set.univ := by
      simp only [Matroid.mapEquiv_ground_eq, hE, Set.image_univ, Equiv.range_eq_univ]
    change ((M p.1).mapEquiv p.2.symm).E.toFinset = _
    rw [he]
    simp
  · intro p
    rw [Matroid.mapEquiv_eq_map, (M p.1).eRank_map p.2.symm.injective.injOn, hr]
  · intro l hl p
    rw [Finset.sum_product]
    simp_rw [fun i => sum_relabels_rankSequence (M i) (by simp [hE i]) l hl p (w i)]
    have hp := congrArg (fun v : List ℕ →₀ ℤ => v p) h
    simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      Finsupp.zero_apply, zsmul_eq_mul, Int.cast_id] using hp

/-- A rational-valued function on rank-`r` full-ground matroids that respects
signed relations of base-polytope indicators. -/
def IsMatroidValuationOnRank {α : Type u} [Fintype α] (r : ℕ) (f : Matroid α → ℚ) : Prop :=
  ∀ (ι : Type u) (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α),
    (∀ i, (M i).E = Set.univ) → (∀ i, (M i).eRank.toNat = r) →
      MatroidBasePolytopeRelation s w M → (∑ i ∈ s, (w i : ℚ) * f (M i)) = 0

/-- An isomorphism-invariant valuation respects every integer relation of G-vectors. -/
theorem IsMatroidValuationOnRank.sum_eq_zero_of_GInvariant {ι α : Type u} [Fintype α]
    {r : ℕ} {f : Matroid α → ℚ} (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M)
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α)
    (hE : ∀ i, (M i).E = Set.univ) (hr : ∀ i, (M i).eRank.toNat = r)
    (h : (∑ i ∈ s, w i • Finsupp.mapRange (Nat.cast : ℕ → ℤ) (by simp) (matroidGInvariant (M i))) =
      0) :
    (∑ i ∈ s, (w i : ℚ) * f (M i)) = 0 := by
  let S := s ×ˢ (Finset.univ : Finset (Equiv.Perm α))
  let N (p : ι × Equiv.Perm α) := (M p.1).mapEquiv p.2.symm
  have he (p : ι × Equiv.Perm α) : (N p).E = Set.univ := by
    simp only [N, Matroid.mapEquiv_ground_eq, hE, Set.image_univ, Equiv.range_eq_univ]
  have hn (p : ι × Equiv.Perm α) : (N p).eRank.toNat = r := by
    change ((M p.1).mapEquiv p.2.symm).eRank.toNat = r
    rw [Matroid.mapEquiv_eq_map, (M p.1).eRank_map p.2.symm.injective.injOn, hr]
  have hz := hval _ S (fun p => w p.1) N he hn
    (matroidBasePolytopeRelation_relabel_of_GInvariant s w M r hE hr h)
  have hf (i : ι) (σ : Equiv.Perm α) : f ((M i).mapEquiv σ) = f (M i) := hinv _ (hE i) (hr i) σ
  simp only [S, Finset.sum_product, N, hf, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hz
  rw [← Finset.mul_sum] at hz
  have hcard : (Fintype.card (Equiv.Perm α) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hz).resolve_left hcard

private theorem clear_rat_weights {ι : Type*} (s : Finset ι) (w : ι → ℚ) :
    ∃ (d : ℚ) (z : ι → ℤ), d ≠ 0 ∧ ∀ i ∈ s, (z i : ℚ) = d * w i := by
  let d : ℚ := ∏ i ∈ s, ((w i).den : ℚ)
  let z (i : ι) : ℤ := (∏ j ∈ s.erase i, ((w j).den : ℤ)) * (w i).num
  refine ⟨d, z, Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (w i).den_nz), ?_⟩
  intro i hi
  have hnum : ((w i).num : ℚ) = (w i).den * w i := by
    have hden : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).den_nz
    have hq := (div_eq_iff hden).mp (Rat.num_div_den (w i))
    simpa only [mul_comm] using hq
  simp only [z, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hnum, ← mul_assoc, d,
    Finset.prod_erase_mul _ _ hi]

/-- The G-vector with rational coefficients, for linear factorization of valuations. -/
def matroidGInvariantRat {α : Type*} [Fintype α] (M : Matroid α) : List ℕ →₀ ℚ :=
  Finsupp.mapRange (Nat.cast : ℕ → ℚ) (by simp) (matroidGInvariant M)

/-- The rational G-vector respects signed relations of base-polytope indicators. -/
theorem matroidGInvariantRat_valuative {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α) (h : MatroidBasePolytopeRelation s w M)
    (E : Finset α) (hE : ∀ i, (M i).E.toFinset = E) :
    (∑ i ∈ s, (w i : ℚ) • matroidGInvariantRat (M i)) = 0 := by
  ext p
  have hp := congrArg (fun v : List ℕ →₀ ℤ => v p) (matroidGInvariant_valuative s w M h E hE)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
    Finsupp.zero_apply, zsmul_eq_mul, Int.cast_id] at hp
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, matroidGInvariantRat,
    Finsupp.mapRange_apply, Finsupp.zero_apply, smul_eq_mul]
  exact_mod_cast hp

/-- An isomorphism-invariant valuation also respects every rational relation of G-vectors. -/
theorem IsMatroidValuationOnRank.sum_eq_zero_of_GInvariantRat {ι α : Type u} [Fintype α]
    {r : ℕ} {f : Matroid α → ℚ} (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M)
    (s : Finset ι) (w : ι → ℚ) (M : ι → Matroid α)
    (hE : ∀ i, (M i).E = Set.univ) (hr : ∀ i, (M i).eRank.toNat = r)
    (h : (∑ i ∈ s, w i • matroidGInvariantRat (M i)) = 0) :
    (∑ i ∈ s, w i * f (M i)) = 0 := by
  obtain ⟨d, z, hd, hz⟩ := clear_rat_weights s w
  have hscale (g : ι → ℚ) : (∑ i ∈ s, (z i : ℚ) * g i) = d * ∑ i ∈ s, w i * g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hz i hi, mul_assoc]
  have hint : (∑ i ∈ s, z i • Finsupp.mapRange (Nat.cast : ℕ → ℤ) (by simp)
      (matroidGInvariant (M i))) = 0 := by
    ext p
    have hp := congrArg (fun v : List ℕ →₀ ℚ => v p) h
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, matroidGInvariantRat,
      Finsupp.mapRange_apply, Finsupp.zero_apply, smul_eq_mul] at hp
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      zsmul_eq_mul, Finsupp.zero_apply, Int.cast_id]
    have hcast : ((∑ i ∈ s, z i * (matroidGInvariant (M i) p : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast
      rw [hscale (fun i => (matroidGInvariant (M i) p : ℚ)), hp, mul_zero]
    exact_mod_cast hcast
  have hzero := hval.sum_eq_zero_of_GInvariant hinv s z M hE hr hint
  rw [hscale (fun i => f (M i))] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hd

/-- Derksen–Fink universality for matroids of fixed rank on a fixed labeled ground.
Every rational-valued, relabeling-invariant valuation is a linear function of G. -/
theorem matroidGInvariant_universal {α : Type u} [Fintype α] (r : ℕ) (f : Matroid α → ℚ)
    (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : (List ℕ →₀ ℚ) →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      M.E = Set.univ → M.eRank.toNat = r → L (matroidGInvariantRat M) = f M := by
  let T := {M : Matroid α // M.E = Set.univ ∧ M.eRank.toNat = r}
  let P := Finsupp.linearCombination ℚ (fun M : T => matroidGInvariantRat M.val)
  let Q := Finsupp.linearCombination ℚ (fun M : T => f M.val)
  have hk : LinearMap.ker P ≤ LinearMap.ker Q := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    change (∑ i ∈ w.support, w i • matroidGInvariantRat i.val) = 0 at hw
    change (∑ i ∈ w.support, w i * f i.val) = 0
    exact hval.sum_eq_zero_of_GInvariantRat hinv w.support w Subtype.val
      (fun i => i.prop.1) (fun i => i.prop.2) hw
  let h : LinearMap.range P →ₗ[ℚ] ℚ :=
    ((LinearMap.ker P).liftQ Q hk).comp P.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := h.exists_extend
  refine ⟨L, fun M hE hr => ?_⟩
  let t : T := ⟨M, hE, hr⟩
  let w : T →₀ ℚ := Finsupp.single t 1
  have hP : P w = matroidGInvariantRat M := by simp [P, w, t]
  have hQ : Q w = f M := by simp [Q, w, t]
  have he := DFunLike.congr_fun hL (⟨P w, LinearMap.mem_range_self P w⟩ : LinearMap.range P)
  change L (P w) = ((LinearMap.ker P).liftQ Q hk) (P.quotKerEquivRange.symm ⟨P w, _⟩) at he
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at he
  change L (P w) = Q w at he
  simpa only [hP, hQ] using he

/-- Among relabeling-invariant functions, valuativity is equivalent to linear
factorization through the rational G-vector. -/
theorem isMatroidValuationOnRank_iff_GInvariant_linear {α : Type u} [Fintype α]
    (r : ℕ) (f : Matroid α → ℚ)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    IsMatroidValuationOnRank r f ↔
      ∃ L : (List ℕ →₀ ℚ) →ₗ[ℚ] ℚ, ∀ M : Matroid α,
        M.E = Set.univ → M.eRank.toNat = r → L (matroidGInvariantRat M) = f M := by
  refine ⟨fun h => matroidGInvariant_universal r f h hinv, ?_⟩
  rintro ⟨L, hL⟩ ι s w M hE hr h
  have hv := congrArg L (matroidGInvariantRat_valuative s w M h Finset.univ (fun i => by simp [hE i]))
  simpa only [map_sum, map_smul, map_zero, smul_eq_mul, fun i => hL (M i) (hE i) (hr i)] using hv

/-- The finite index set of binary rank sequences on an `n`-element ground. -/
def matroidBinaryRankSequences (n : ℕ) : Finset (List ℕ) :=
  Finset.univ.image (fun v : Fin n → Fin 2 => List.ofFn fun i => (v i).val)

theorem matroidGInvariantRat_support_subset_binaryRankSequences {α : Type*} [Fintype α]
    (M : Matroid α) (hE : M.E = Set.univ) :
    (matroidGInvariantRat M).support ⊆ matroidBinaryRankSequences (Fintype.card α) := by
  intro p hp
  have hn : matroidGInvariant M p ≠ 0 := by
    intro h
    exact (Finsupp.mem_support_iff.mp hp) (by simp [matroidGInvariantRat, h])
  rw [matroidGInvariant_apply] at hn
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hl
  obtain ⟨hlnd, hlE⟩ := mem_groundOrderings.mp hl
  subst p
  have hground : M.E.toFinset = Finset.univ := by ext a; simp [hE]
  have hlen : (matroidRankSequence M l).length = Fintype.card α := by
    rw [matroidRankSequence_length, ← List.toFinset_card_of_nodup hlnd, hlE, hground, Finset.card_univ]
  let v (i : Fin (Fintype.card α)) : Fin 2 :=
    ⟨(matroidRankSequence M l)[i.val]'(hlen.symm ▸ i.isLt),
      Nat.lt_succ_of_le (matroidRankSequence_entry_le_one M l (hlen.symm ▸ i.isLt))⟩
  apply Finset.mem_image.mpr
  refine ⟨v, Finset.mem_univ _, ?_⟩
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intros
    simp only [List.getElem_ofFn, v]

/-- At fixed ground and rank the finitely many G-coefficients span all
rational-valued, relabeling-invariant valuations. -/
theorem matroidGInvariant_coefficients_span_valuations {α : Type u} [Fintype α]
    (r : ℕ) (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ c : List ℕ → ℚ, ∀ M : Matroid α, M.E = Set.univ → M.eRank.toNat = r →
      f M = ∑ p ∈ matroidBinaryRankSequences (Fintype.card α), c p * (matroidGInvariant M p : ℚ) := by
  obtain ⟨L, hL⟩ := matroidGInvariant_universal r f hval hinv
  refine ⟨fun p => L (Finsupp.single p 1), fun M hE hr => ?_⟩
  let g := matroidGInvariantRat M
  have hg (p : List ℕ) : g p = (matroidGInvariant M p : ℚ) := rfl
  calc
    f M = L g := (hL M hE hr).symm
    _ = L (∑ p ∈ g.support, Finsupp.single p (g p)) := congrArg L (Finsupp.sum_single g).symm
    _ = ∑ p ∈ g.support, L (Finsupp.single p 1) * (matroidGInvariant M p : ℚ) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [show (Finsupp.single p (g p) : List ℕ →₀ ℚ) = g p • Finsupp.single p 1 by simp, map_smul,
        smul_eq_mul, hg, mul_comm]
    _ = _ := Finset.sum_subset (matroidGInvariantRat_support_subset_binaryRankSequences M hE)
      (fun p _ hp => by rw [← hg, Finsupp.notMem_support_iff.mp hp, mul_zero])

/-- The ordinary Tutte polynomial with rational coefficients. -/
def matroidTuttePolynomialRat {α : Type*} [Fintype α] (M : Matroid α) : MvPolynomial Bool ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (matroidTuttePolynomial M)

/-- Preservation of signed Tutte relations by the G-invariant gives linear
Tutte factorization of all rational-valued, relabeling-invariant valuations
on the given fixed-rank class. -/
theorem matroidTutte_universal_on_of_integer_GInvariant_relations {α : Type u} [Fintype α]
    (r : ℕ) (C : Matroid α → Prop)
    (hRelations : ∀ (ι : Type u) (s : Finset ι) (w : ι → ℤ) (M : ι → Matroid α),
      (∀ i ∈ s, C (M i)) → (∀ i ∈ s, (M i).E = Set.univ) →
      (∀ i ∈ s, (M i).eRank.toNat = r) →
      (∑ i ∈ s, w i • matroidTuttePolynomial (M i)) = 0 →
      ∀ p : List ℕ, ∑ i ∈ s, w i * (matroidGInvariant (M i) p : ℤ) = 0)
    (f : Matroid α → ℚ) (hval : IsMatroidValuationOnRank r f)
    (hinv : ∀ (M : Matroid α), M.E = Set.univ → M.eRank.toNat = r →
      ∀ σ : Equiv.Perm α, f (M.mapEquiv σ) = f M) :
    ∃ L : MvPolynomial Bool ℚ →ₗ[ℚ] ℚ, ∀ M : Matroid α,
      C M → M.E = Set.univ → M.eRank.toNat = r → L (matroidTuttePolynomialRat M) = f M := by
  let T := {M : Matroid α // C M ∧ M.E = Set.univ ∧ M.eRank.toNat = r}
  let P := Finsupp.linearCombination ℚ (fun M : T => matroidTuttePolynomialRat M.val)
  let Q := Finsupp.linearCombination ℚ (fun M : T => f M.val)
  have hk : LinearMap.ker P ≤ LinearMap.ker Q := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    change (∑ i ∈ w.support, w i • matroidTuttePolynomialRat i.val) = 0 at hw
    change (∑ i ∈ w.support, w i * f i.val) = 0
    obtain ⟨d, z, hd, hz⟩ := clear_rat_weights w.support w
    have hT : (∑ i ∈ w.support, z i • matroidTuttePolynomial i.val) = 0 := by
      apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      simp only [map_sum, map_zsmul, map_zero]
      change (∑ i ∈ w.support, z i • matroidTuttePolynomialRat i.val) = 0
      rw [← smul_zero d, ← hw, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_smul, ← hz i hi, Int.cast_smul_eq_zsmul]
    have hG : (∑ i ∈ w.support, (w i : ℚ) • matroidGInvariantRat i.val) = 0 := by
      ext p
      have h := hRelations T w.support z Subtype.val
        (fun i _ => i.prop.1) (fun i _ => i.prop.2.1) (fun i _ => i.prop.2.2) hT p
      have h' : (∑ i ∈ w.support, (z i : ℚ) * (matroidGInvariant i.val p : ℚ)) = 0 := by exact_mod_cast h
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.zero_apply,
        matroidGInvariantRat, Finsupp.mapRange_apply, smul_eq_mul]
      have hscale : d * ∑ i ∈ w.support, w i * (matroidGInvariant i.val p : ℚ) = 0 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl (fun i hi => by rw [← mul_assoc, ← hz i hi])).trans h'
      exact (mul_eq_zero.mp hscale).resolve_left hd
    exact hval.sum_eq_zero_of_GInvariantRat hinv w.support w Subtype.val
      (fun i => i.prop.2.1) (fun i => i.prop.2.2) hG
  let h : LinearMap.range P →ₗ[ℚ] ℚ :=
    ((LinearMap.ker P).liftQ Q hk).comp P.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := h.exists_extend
  refine ⟨L, fun M hC hE hr => ?_⟩
  let t : T := ⟨M, hC, hE, hr⟩
  let w : T →₀ ℚ := Finsupp.single t 1
  have hP : P w = matroidTuttePolynomialRat M := by simp [P, w, t]
  have hQ : Q w = f M := by simp [Q, w, t]
  have he := DFunLike.congr_fun hL (⟨P w, LinearMap.mem_range_self P w⟩ : LinearMap.range P)
  change L (P w) = ((LinearMap.ker P).liftQ Q hk) (P.quotKerEquivRange.symm ⟨P w, _⟩) at he
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at he
  change L (P w) = Q w at he
  simpa only [hP, hQ] using he


end
end DaisyRips
