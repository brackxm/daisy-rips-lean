/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Homology.SmallSingularChains
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits Opposite Convexity Topology
open scoped Simplicial

universe w v u

namespace DaisyRips

/-- A compact space embedded in finite real coordinates has a positive
coordinate-distance threshold subordinate to the pullback of a two-set
open cover under an actual continuous map. The induced metric preserves
the space's existing topology. -/
theorem compactCoordinate_openCover_locality
    {A J X : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype J]
    [TopologicalSpace X] (coord : A → J → ℝ) (hc : IsEmbedding coord)
    (f : C(A,X)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V=Set.univ) :
    ∃ ε > 0,∀ x : A,
      (∀ y : A,dist (coord y) (coord x) < ε → f y∈U) ∨
      (∀ y : A,dist (coord y) (coord x) < ε → f y∈V) := by
  let : MetricSpace A := hc.comapMetricSpace coord
  let c : Bool → Set A := fun b=>if b then f ⁻¹' V else f ⁻¹' U
  have hopen : ∀ b,IsOpen (c b) := by
    intro b
    cases b
    · exact hU.preimage f.continuous
    · exact hV.preimage f.continuous
  have hcov : Set.univ ⊆ ⋃ b,c b := by
    intro x _
    have hx : f x∈U ∪ V := by rw [hcover];trivial
    rcases hx with hx|hx
    · exact Set.mem_iUnion.mpr ⟨false,hx⟩
    · exact Set.mem_iUnion.mpr ⟨true,hx⟩
  obtain ⟨ε,hε,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  refine ⟨ε,hε,?_⟩
  intro x
  obtain ⟨b,hb⟩ := hball x (Set.mem_univ x)
  cases b
  · exact Or.inl (fun y hy=>hb (Metric.mem_ball.mpr hy))
  · exact Or.inr (fun y hy=>hb (Metric.mem_ball.mpr hy))

/-- One positive threshold works for an actual finite family of continuous
maps from the same compact coordinate domain. -/
theorem finiteFamilyCoordinate_openCover_locality
    {A J X ι : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype J]
    [TopologicalSpace X] (coord : A → J → ℝ) (hc : IsEmbedding coord)
    (F : Finset ι) (f : ι → C(A,X)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V=Set.univ) :
    ∃ ε > 0,∀ i∈F,∀ x : A,
      (∀ y : A,dist (coord y) (coord x) < ε → f i y∈U) ∨
      (∀ y : A,dist (coord y) (coord x) < ε → f i y∈V) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i F _hi ih =>
    obtain ⟨δ,hδ,hfirst⟩ := compactCoordinate_openCover_locality coord hc (f i) U V hU hV hcover
    obtain ⟨ε,hε,hold⟩ := ih
    refine ⟨min δ ε,lt_min hδ hε,?_⟩
    intro j hj x
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (hfirst x).imp
        (fun h y hy=>h y (hy.trans_le (min_le_left _ _)))
        (fun h y hy=>h y (hy.trans_le (min_le_left _ _)))
    · exact (hold j hj x).imp
        (fun h y hy=>h y (hy.trans_le (min_le_right _ _)))
        (fun h y hy=>h y (hy.trans_le (min_le_right _ _)))


/-- The actual continuous ULift map of a continuous finite simplex map. -/
noncomputable def finiteSimplexLiftMap {m n : ℕ}
    (a : C(StdSimplex ℝ (Fin (m+1)),StdSimplex ℝ (Fin (n+1)))) :
    SimplexCategory.toTop.{w}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{w}.obj ⦋n⦌ :=
  TopCat.ofHom ⟨fun x=>ULift.up (a x.down),
    continuous_uliftUp.comp (a.continuous.comp continuous_uliftDown)⟩

/-- An actual singular simplex precomposed with the actual continuous
lift of a finite simplex map is an actual singular simplex. -/
noncomputable def singularSimplexPrecompose {m n : ℕ} (X : TopCat.{w})
    (σ : SimplexCategory.toTop.{w}.obj ⦋n⦌ ⟶ X)
    (a : C(StdSimplex ℝ (Fin (m+1)),StdSimplex ℝ (Fin (n+1)))) :
    (TopCat.toSSet.obj X).obj (op ⦋m⦌) :=
  ULift.up (finiteSimplexLiftMap a ≫ σ)

/-- A finite family of actual singular simplices has one positive coordinate
mesh threshold making every sufficiently small continuous precomposition
an actual small singular simplex subordinate to the open cover. -/
theorem finiteSingularSimplex_openCover_locality {ι : Type*}
    (X : TopCat.{w}) (n : ℕ) (F : Finset ι)
    (σ : ι → (SimplexCategory.toTop.{w}.obj ⦋n⦌ ⟶ X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V=Set.univ) :
    ∃ ε > 0,∀ i∈F,∀ (m : ℕ)
      (a : C(StdSimplex ℝ (Fin (m+1)),StdSimplex ℝ (Fin (n+1)))),
      (∀ x y,dist ((a x).weights : Fin (n+1) → ℝ) ((a y).weights) < ε) →
      singularSimplexPrecompose X (σ i) a ∈
        (smallSingularSubset X U V).obj (op ⦋m⦌) := by
  let coord : StdSimplex ℝ (Fin (n+1)) → Fin (n+1) → ℝ := fun x=>x.weights
  let f : ι → C(StdSimplex ℝ (Fin (n+1)),X) := fun i=>
    ⟨fun x=>(σ i).hom (ULift.up x),(σ i).hom.continuous.comp continuous_uliftUp⟩
  obtain ⟨ε,hε,hlocal⟩ := finiteFamilyCoordinate_openCover_locality coord
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))) F f U V hU hV hcover
  refine ⟨ε,hε,?_⟩
  intro i hi m a hmesh
  apply (smallSingularSubset_mem X U V (op ⦋m⦌) _).mpr
  rcases hlocal i hi (a (StdSimplex.single (0 : Fin (m+1)))) with h|h
  · left
    intro t
    change (σ i).hom (ULift.up (a t.down))∈U
    exact h (a t.down) (hmesh t.down (StdSimplex.single (0 : Fin (m+1))))
  · right
    intro t
    change (σ i).hom (ULift.up (a t.down))∈V
    exact h (a t.down) (hmesh t.down (StdSimplex.single (0 : Fin (m+1))))

/-- A genuine small singular generator factors through the actual small
chain inclusion. This supplies the chain-level form of the locality result. -/
theorem smallSingularGenerator_lifts
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    (R : C) (X : TopCat.{w}) (U V : Set X) (n : ℕ)
    (s : (TopCat.toSSet.obj X).obj (op ⦋n⦌))
    (hs : s ∈ (smallSingularSubset X U V).obj (op ⦋n⦌)) :
    ∃ g : R ⟶ (smallSingularChainComplex R X U V).X n,
      g ≫ (smallSingularToAll R X U V).f n=(TopCat.toSSet.obj X).ιChainComplex s := by
  refine ⟨(smallSingularSubset X U V : SSet).ιChainComplex ⟨s,hs⟩,?_⟩
  exact SSet.ι_chainComplexMap_f (smallSingularSubset X U V : SSet) (TopCat.toSSet.obj X)
    (smallSingularSubset X U V).ι R ⟨s,hs⟩

end DaisyRips
