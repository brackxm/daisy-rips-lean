/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.AbstractComplexSingularComparison
import DaisyRips.Homology.MaximalSimplexHomology

open AlgebraicTopology CategoryTheory SimplexCategory Finset
open scoped Classical Simplicial

namespace DaisyRips

noncomputable section

/-- A face given by a strictly ordered list of actual vertices defines a
nondegenerate simplex in the standard-simplex model. -/
def abstractComplexOrderedSimplex {V : Type} [Finite V] [DecidableEq V]
    {n d : ℕ} (K : AbstractSimplicialComplex V) (e : V ↪ Fin (n + 1))
    (vertices : Fin (d + 1) → V) (hmono : StrictMono (e ∘ vertices))
    (hface : Finset.univ.image vertices ∈ K) :
    (abstractComplexSubcomplex K e : SSet.{0}).nonDegenerate d := by
  let X := abstractComplexSubcomplex K e
  let x : (Δ[n] : SSet.{0}) _⦋d⦌ := SSet.stdSimplex.objMk
    (OrderHom.mk (e ∘ vertices) hmono.monotone)
  have hx : x ∈ X.obj (Opposite.op ⦋d⦌) := by
    apply (mem_abstractComplexSubcomplex_iff K e x).mpr
    refine ⟨_, hface, fun i => ?_⟩
    exact Finset.mem_map.mpr ⟨vertices i, Finset.mem_image_of_mem vertices (Finset.mem_univ _), rfl⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  apply (SSet.nonDegenerate_iff_of_mono X.ι ⟨x, hx⟩).mp
  exact (SSet.stdSimplex.mem_nonDegenerate_iff_strictMono x).2 hmono

/-- A maximal abstract face gives a normalized simplex with no nondegenerate
coface one degree higher. -/
theorem abstractComplexOrderedSimplex_maximal {V : Type} [Finite V] [DecidableEq V]
    {n d : ℕ} (K : AbstractSimplicialComplex V) (e : V ↪ Fin (n + 1))
    (vertices : Fin (d + 1) → V) (hmono : StrictMono (e ∘ vertices))
    (hface : Finset.univ.image vertices ∈ K)
    (hmax : ∀ F ∈ K, Finset.univ.image vertices ⊆ F → F = Finset.univ.image vertices) :
    ∀ (y : (abstractComplexSubcomplex K e : SSet.{0}).nonDegenerate (d+1)) (i : Fin (d+2)),
      (abstractComplexSubcomplex K e : SSet.{0}).δ i y.val ≠
        (abstractComplexOrderedSimplex K e vertices hmono hface).val := by
  intro y i he
  let X := abstractComplexSubcomplex K e
  have hy : StrictMono y.val.val :=
    (SSet.stdSimplex.mem_nonDegenerate_iff_strictMono y.val.val).1
      ((SSet.nonDegenerate_iff_of_mono X.ι y.val).2 y.prop)
  obtain ⟨F, hF, hrange⟩ := (mem_abstractComplexSubcomplex_iff K e y.val.val).mp y.val.prop
  have hcard : d+2 ≤ F.card := by
    have hinj := hy.injective
    have hs : Finset.univ.image y.val.val ⊆ F.map e := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      exact hrange j
    have hh := Finset.card_le_card hs
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] using hh
  have hsub : Finset.univ.image vertices ⊆ F := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    have hh : y.val.val (i.succAbove j) = e (vertices j) := by
      exact congrArg (fun z : (X : SSet.{0}) _⦋d⦌ => z.val j) he
    have hmem := hrange (i.succAbove j)
    rw [hh] at hmem
    simpa using hmem
  have hcard' : (Finset.univ.image vertices).card = d+1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => hmono.injective (congrArg e h))]
    simp
  rw [hmax F hF hsub, hcard'] at hcard
  omega

/-- A finite ambient vertex order can place both vertices of each opposite
pair consecutively, in the chosen order of the pairs. -/
theorem exists_pair_order_embedding {V : Type} [Fintype V] (f : Fin 8 × Bool ↪ V) :
    ∃ (n : ℕ) (e : V ↪ Fin (n+1)), ∀ b : Fin 8 → Bool,
      StrictMono (fun i => e (f (i, b i))) := by
  let r := Equiv.ofInjective f f.injective
  let pos (p : Fin 8 × Bool) : ℕ := 2 * p.1.val + (if p.2 then 1 else 0)
  have hpos (p : Fin 8 × Bool) : pos p < 16 := by
    rcases p with ⟨i,b⟩
    cases b <;> simp [pos] <;> omega
  have hposInj : Function.Injective pos := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c <;> simp [pos] at h <;>
      first | omega | exact congrArg (fun k : Fin 8 => (k, _)) (Fin.ext (by omega))
  let value (x : V) : ℕ := if hx : x ∈ Set.range f then pos (r.symm ⟨x,hx⟩)
    else 16 + (Fintype.equivFin V x).val
  have hval (x : V) : value x < 16 + Fintype.card V + 1 := by
    by_cases hx : x ∈ Set.range f
    · have hsmall := hpos (r.symm ⟨x, hx⟩)
      simp only [value, dite_eq_left hx]
      omega
    · have hsmall := (Fintype.equivFin V x).isLt
      simp only [value, dite_eq_right hx]
      omega
  refine ⟨16 + Fintype.card V, ⟨fun x => ⟨value x, hval x⟩, ?_⟩, ?_⟩
  · intro x y heq
    have he := congrArg Fin.val heq
    by_cases hx : x ∈ Set.range f <;> by_cases hy : y ∈ Set.range f
    · simp only [value, dite_eq_left hx, dite_eq_left hy] at he
      have hh := r.symm.injective (hposInj he)
      exact congrArg Subtype.val hh
    · have hh := hpos (r.symm ⟨x,hx⟩)
      simp only [value, dite_eq_left hx, dite_eq_right hy] at he
      omega
    · have hh := hpos (r.symm ⟨y,hy⟩)
      simp only [value, dite_eq_right hx, dite_eq_left hy] at he
      omega
    · simp only [value, dite_eq_right hx, dite_eq_right hy] at he
      exact (Fintype.equivFin V).injective (Fin.ext (by omega))
  · intro b i j hij
    have hi : f (i,b i) ∈ Set.range f := ⟨_,rfl⟩
    have hj : f (j,b j) ∈ Set.range f := ⟨_,rfl⟩
    change value (f (i,b i)) < value (f (j,b j))
    simp only [value, dite_eq_left hi, dite_eq_left hj, r, Equiv.ofInjective_symm_apply, pos]
    have hlt : i.val < j.val := hij
    cases b i <;> cases b j <;> simp <;> omega

end
end DaisyRips
