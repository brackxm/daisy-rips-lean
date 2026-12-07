/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Matroid.ParallelPairCoreTutte

open Set Finset
open scoped Classical Matroid

namespace DaisyRips
noncomputable section

private abbrev PairGround : ℕ → Type
  | 0 => Fin 0
  | m + 1 => PairGround m ⊕ Bool

private instance (m : ℕ) : Fintype (PairGround m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ m ih => exact inferInstanceAs (Fintype (PairGround m ⊕ Bool))

private def pairModel : (m : ℕ) → Matroid (PairGround m)
  | 0 => Matroid.emptyOn _
  | m + 1 => (pairModel m).sum (finiteUniformMatroid 1 (Set.univ : Set Bool))

private def pairLabel : (m : ℕ) → PairGround m ≃ Fin m × Bool
  | 0 => Equiv.equivOfIsEmpty _ _
  | m + 1 =>
      (Equiv.sumCongr (pairLabel m) ((Equiv.uniqueProd (β := Fin 1) (α := Bool)).symm)).trans
        ((Equiv.sumProdDistrib (Fin m) (Fin 1) Bool).symm.trans
          (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool)))

private theorem pairLabel_left (m : ℕ) (x : PairGround m) :
    (pairLabel (m + 1) (Sum.inl x)).1 = (pairLabel m x).1.castSucc := rfl

private theorem pairLabel_right (m : ℕ) (x : Bool) :
    (pairLabel (m + 1) (Sum.inr x)).1 = Fin.last m := by
  change finSumFinEquiv (Sum.inr (default : Fin 1)) = Fin.last m
  apply Fin.ext
  rfl

private theorem pairModel_ground (m : ℕ) : (pairModel m).E = Set.univ := by
  induction m with
  | zero => exact Set.eq_univ_of_forall (fun x => Fin.elim0 x)
  | succ m ih =>
    change ((pairModel m).sum (finiteUniformMatroid 1 (Set.univ : Set Bool))).E = _
    rw [Matroid.sum_ground, ih, finiteUniformMatroid_ground]
    ext x
    cases x <;> simp

private theorem pairModel_indep (m : ℕ) (I : Set (PairGround m)) :
    (pairModel m).Indep I ↔ Set.InjOn (Prod.fst ∘ pairLabel m) I := by
  induction m with
  | zero =>
    have h : I = ∅ := by ext x; exact Fin.elim0 x
    simp [h, pairModel]
  | succ m ih =>
    change ((pairModel m).sum (finiteUniformMatroid 1 (Set.univ : Set Bool))).Indep I ↔ _
    rw [Matroid.sum_indep_iff, ih, finiteUniformMatroid_indep_iff, and_iff_right (Set.subset_univ _),
      Set.ncard_le_one_iff_subsingleton]
    constructor
    · rintro ⟨hl, hr⟩ (x | x) hx (y | y) hy hxy
      all_goals dsimp only [Function.comp_apply] at hxy
      · rw [pairLabel_left, pairLabel_left] at hxy
        exact congrArg Sum.inl (hl hx hy (Fin.castSucc_injective _ hxy))
      · rw [pairLabel_left, pairLabel_right] at hxy
        exact (Fin.castSucc_ne_last _ hxy).elim
      · rw [pairLabel_right, pairLabel_left] at hxy
        exact (Fin.castSucc_ne_last _ hxy.symm).elim
      · exact congrArg Sum.inr (hr hx hy)
    · intro h
      constructor
      · intro x hx y hy he
        apply Sum.inl_injective
        apply h hx hy
        change (pairLabel (m + 1) (Sum.inl x)).1 = (pairLabel (m + 1) (Sum.inl y)).1
        rw [pairLabel_left, pairLabel_left]
        exact congrArg Fin.castSucc he
      · intro x hx y hy
        apply Sum.inr_injective
        apply h hx hy
        change (pairLabel (m + 1) (Sum.inr x)).1 = (pairLabel (m + 1) (Sum.inr y)).1
        rw [pairLabel_right, pairLabel_right]

private def pairModelIso {α : Type*} {M : Matroid α} (P : ParallelPairPartition M) :
    MatroidGroundIso M (pairModel P.blocks) := by
  let Q := pairModel P.blocks
  let eQ : Q.E ≃ PairGround P.blocks :=
    (Set.equivOfEq (pairModel_ground P.blocks)).trans (Equiv.Set.univ _)
  let e : M.E ≃ Q.E := P.label.trans ((pairLabel P.blocks).symm.trans eQ.symm)
  refine MatroidGroundIso.ofIndepEquiv M Q e fun I => ?_
  rw [P.indep_iff, Matroid.restrictSubtype_indep_iff, pairModel_indep,
    Set.image_image]
  have he (x : M.E) : (pairLabel P.blocks (e x).val).1 = (P.label x).1 := by simp [e, eQ]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg (fun z => (e z).val) (h hx hy (by simpa [he] using hxy))
  · intro h x hx y hy hxy
    apply e.injective
    apply Subtype.ext
    apply h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    simpa [he] using hxy

private theorem pairModel_dual (m : ℕ) : (pairModel m)✶ = pairModel m := by
  induction m with
  | zero => simp [pairModel]
  | succ m ih =>
    let U := finiteUniformMatroid 1 (Set.univ : Set Bool)
    have hU : U✶ = U := by
      change (finiteUniformMatroid 1 (Set.univ : Set Bool))✶ = _
      rw [finiteUniformMatroid_dual _ _ (by simp)]
      simp [U]
    change ((pairModel m).sum U)✶ = (pairModel m).sum U
    refine Matroid.ext_isBase rfl fun B hB => ?_
    have hG : ((pairModel m).sum U).E = Set.univ := pairModel_ground (m + 1)
    rw [Matroid.dual_isBase_iff, Matroid.sum_isBase_iff, Matroid.sum_isBase_iff, hG]
    have hL : Sum.inl ⁻¹' (Set.univ \ B) = (pairModel m).E \ (Sum.inl ⁻¹' B) := by
      rw [pairModel_ground, Set.preimage_sdiff, Set.preimage_univ]
    have hR : Sum.inr ⁻¹' (Set.univ \ B) = U.E \ (Sum.inr ⁻¹' B) := by
      rw [Set.preimage_sdiff, Set.preimage_univ]
      rfl
    have hL' : Sum.inl ⁻¹' B ⊆ (pairModel m).E := by rw [pairModel_ground]; exact Set.subset_univ _
    have hR' : Sum.inr ⁻¹' B ⊆ U.E := Set.subset_univ _
    rw [hL, hR, ← Matroid.dual_isBase_iff hL', ← Matroid.dual_isBase_iff hR', ih, hU]

/-- A partition into rank-one pairs remains such a partition under duality. -/
def ParallelPairPartition.dual {α : Type*} {M : Matroid α} (P : ParallelPairPartition M) :
    ParallelPairPartition M✶ := by
  let Q := pairModel P.blocks
  let he : MatroidGroundIso M✶ Q := by
    change MatroidGroundIso M✶ (pairModel P.blocks)
    rw [← pairModel_dual P.blocks]
    exact (pairModelIso P).dual
  let e := he.toEquiv
  let label := e.trans ((Set.equivOfEq (pairModel_ground P.blocks)).trans
    ((Equiv.Set.univ _).trans (pairLabel P.blocks)))
  refine ⟨P.blocks, label, fun I => ?_⟩
  rw [he.indep_iff, Matroid.restrictSubtype_indep_iff, pairModel_indep, Set.image_image]
  change Set.InjOn (Prod.fst ∘ pairLabel P.blocks) ((fun x : M✶.E => (e x).val) '' I) ↔ _
  have hL (x : M✶.E) : (label x).1 = (pairLabel P.blocks (e x).val).1 := rfl
  constructor
  · intro h x hx y hy hxy
    apply e.injective
    apply Subtype.ext
    apply h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    change (label x).1 = (label y).1 at hxy
    simpa only [Function.comp_apply, hL] using hxy
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    apply congrArg (fun z => (e z).val) (h hx hy ?_)
    change (label x).1 = (label y).1
    rw [hL, hL]
    exact hxy

/-- The block count determines a partition into rank-one pairs up to ground isomorphism. -/
def ParallelPairPartition.groundIso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (P : ParallelPairPartition M) (Q : ParallelPairPartition N) (h : P.blocks = Q.blocks) :
    MatroidGroundIso M N :=
  (pairModelIso P).trans ((h.symm ▸ pairModelIso Q).symm)

private theorem pairUniform_tutte :
    matroidTuttePolynomial (finiteUniformMatroid 1 (Set.univ : Set Bool)) =
      MvPolynomial.X false + MvPolynomial.X true := by
  let M := finiteUniformMatroid 1 (Set.univ : Set Bool)
  have hR : M.eRank.toNat = 1 := by
    change (finiteUniformMatroid 1 (Set.univ : Set Bool)).eRank.toNat = 1
    rw [finiteUniformMatroid_eRank _ _ (by simp)]; rfl
  have hE : M.E.toFinset = ({false, true} : Finset Bool) := by
    apply Finset.coe_injective
    rw [Set.coe_toFinset]
    have hM : M.E = Set.univ := rfl
    rw [hM]
    ext x
    cases x <;> simp
  have hf : matroidFinsetRank M {false} = 1 :=
    matroidFinsetRank_singleton_of_isNonloop M false (Matroid.indep_singleton.mp (by simp [M]))
  have ht : matroidFinsetRank M {true} = 1 :=
    matroidFinsetRank_singleton_of_isNonloop M true (Matroid.indep_singleton.mp (by simp [M]))
  have hfull : matroidFinsetRank M {false, true} = 1 := by
    rw [← hE, matroidFinsetRank, Set.coe_toFinset, Matroid.eRk_ground, hR]
  change matroidTuttePolynomial M = _
  rw [matroidTuttePolynomial, hE, hR]
  have hp : ({false, true} : Finset Bool).powerset = {∅, {false}, {true}, {false, true}} := by decide
  rw [hp]
  have hempty : matroidFinsetRank M ∅ = 0 := by simp [matroidFinsetRank]
  have hn0 : (∅ : Finset Bool) ∉ ({{false}, {true}, {false, true}} : Finset (Finset Bool)) := by decide
  have hn1 : ({false} : Finset Bool) ∉ ({{true}, {false, true}} : Finset (Finset Bool)) := by decide
  have hn2 : ({true} : Finset Bool) ∉ ({{false, true}} : Finset (Finset Bool)) := by decide
  rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton,
    hempty, hf, ht, hfull]
  norm_num [Finset.card_insert_of_notMem]
  ring

private theorem pairModel_tutte (m : ℕ) : matroidTuttePolynomial (pairModel m) =
    (MvPolynomial.X false + MvPolynomial.X true) ^ m := by
  induction m with
  | zero => simp [pairModel]
  | succ m ih =>
    change matroidTuttePolynomial ((pairModel m).sum (finiteUniformMatroid 1 (Set.univ : Set Bool))) = _
    rw [matroidTuttePolynomial_sum, ih, pairUniform_tutte, pow_succ]

/-- Each rank-one pair contributes one factor of x+y. -/
theorem ParallelPairPartition.tutte {α : Type*} [Fintype α] {M : Matroid α}
    (P : ParallelPairPartition M) : matroidTuttePolynomial M =
      (MvPolynomial.X false + MvPolynomial.X true) ^ P.blocks := by
  have h := (pairModelIso P).finiteMatroidGInvariant_eq
  rw [finiteMatroidGInvariant_eq_ambient, finiteMatroidGInvariant_eq_ambient] at h
  rw [← matroidChainTutte_one_rename, matroidChainTutte_eq_of_GInvariant_eq _ _ h 1,
    matroidChainTutte_one_rename, pairModel_tutte]

/-- The rank equals the number of blocks in a partition into rank-one pairs. -/
theorem ParallelPairPartition.rank_eq_blocks {α : Type*} [Fintype α] {M : Matroid α}
    (P : ParallelPairPartition M) : M.eRank.toNat = P.blocks := by
  have h := congrArg ENat.toNat (pairModelIso P).eRank_eq
  rw [h]
  generalize P.blocks = m
  induction m with
  | zero => simp [pairModel]
  | succ m ih =>
    let U := finiteUniformMatroid 1 (Set.univ : Set Bool)
    have hSum := matroidFinsetRank_sum (pairModel m) U Finset.Subset.rfl Finset.Subset.rfl
    have he : ((pairModel m).sum U).E.toFinset = (pairModel m).E.toFinset.disjSum U.E.toFinset := by
      ext x
      cases x <;> simp [Matroid.sum_ground]
    rw [← he, matroidFinsetRank_ground, matroidFinsetRank_ground,
      matroidFinsetRank_ground] at hSum
    have hu : U.eRank.toNat = 1 := by
      change (finiteUniformMatroid 1 (Set.univ : Set Bool)).eRank.toNat = 1
      rw [finiteUniformMatroid_eRank _ _ (by simp)]; rfl
    exact hSum.trans (by rw [ih, hu])

/-- The size of a partition into rank-one pairs is twice its rank. -/
theorem ParallelPairPartition.card_eq_twice_blocks {α : Type*} [Fintype α] {M : Matroid α}
    (P : ParallelPairPartition M) : M.E.toFinset.card = 2 * P.blocks := by
  have h := Fintype.card_congr P.label
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card',
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

end
end DaisyRips
