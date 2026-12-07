/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Topology.CliqueCoverTopology

open ContinuousMap Convexity Set

namespace DaisyRips

/-- An injectively labeled clique is its actual probability simplex. -/
noncomputable def graphCliqueSimplexMap {I W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (f : I → W) (hcl : G.IsClique (Set.range f)) :
    C(StdSimplex ℝ I,geometricRealization (cliqueComplex G)) := by
  classical
  refine ⟨fun x => ⟨StdSimplex.map f x, (StdSimplex.map f x).support_weights_nonempty,?_⟩,
    (StdSimplex.continuous_map ℝ f).subtype_mk _⟩
  apply hcl.subset
  rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg x.nonneg]
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨i,rfl⟩

theorem graphCliqueSimplexMap_injective {I W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (f : I → W) (hf : Function.Injective f)
    (hcl : G.IsClique (Set.range f)) : Function.Injective (graphCliqueSimplexMap G f hcl) := by
  intro x y h
  apply StdSimplex.ext
  exact Finsupp.mapDomain_injective hf (congrArg (fun z => z.1.weights) h)

theorem graphCliqueSimplexMap_range {I W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (f : I → W) (hf : Function.Injective f)
    (hcl : G.IsClique (Set.range f)) : Set.range (graphCliqueSimplexMap G f hcl)=
      {x | (x.1.weights.support : Set W)⊆Set.range f} := by
  classical
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change ((StdSimplex.map f y).weights.support : Set W)⊆_
    rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg y.nonneg]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨i,rfl⟩
  · intro hx
    obtain ⟨y,hy⟩ := simplexMap_exists_of_support_subset_range f hf x.1 hx
    exact ⟨y,Subtype.ext hy⟩

noncomputable def graphCliqueSimplexHomeomorph {I W : Type*} [Finite I] [Finite W] [DecidableEq W]
    (G : SimpleGraph W) (f : I → W) (hf : Function.Injective f)
    (hcl : G.IsClique (Set.range f)) :
    StdSimplex ℝ I ≃ₜ {x : geometricRealization (cliqueComplex G) |
      (x.1.weights.support : Set W)⊆Set.range f} :=
  ((graphCliqueSimplexMap G f hcl).continuous.isClosedEmbedding
    (graphCliqueSimplexMap_injective G f hf hcl)).isEmbedding.toHomeomorph |>.trans
      (Homeomorph.setCongr (graphCliqueSimplexMap_range G f hf hcl))

end DaisyRips
