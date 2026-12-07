/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.CrossPolytope

open ContinuousMap

namespace DaisyRips

/-- The three opposite pairs of K4 edges, with disjoint edges sharing an axis. -/
def k4EdgeFromAxis (p : Fin 3 × Bool) : (⊤ : SimpleGraph (Fin 4)).edgeSet :=
  ⟨if p.2 then ![s(2,3),s(1,3),s(1,2)] p.1 else ![s(0,1),s(0,2),s(0,3)] p.1,by
    rcases p with ⟨i,b⟩
    fin_cases i <;> cases b <;> decide⟩

theorem k4EdgeFromAxis_bijective : Function.Bijective k4EdgeFromAxis := by decide

theorem k4EdgeFromAxis_adj (p q : Fin 3 × Bool) :
    (⊤ : SimpleGraph (Fin 4)).lineGraph.Adj (k4EdgeFromAxis p) (k4EdgeFromAxis q) ↔
      (crossPolytopeGraph 2).Adj p q := by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  change (k4EdgeFromAxis (i,b)≠k4EdgeFromAxis (j,c) ∧
    ∃ v : Fin 4,v∈(k4EdgeFromAxis (i,b)).1 ∧ v∈(k4EdgeFromAxis (j,c)).1) ↔ i≠j
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> decide

/-- Actual graph isomorphism from the octahedral graph to the line graph of K4. -/
noncomputable def crossPolytopeTwoIsoK4LineGraph :
    crossPolytopeGraph 2 ≃g (⊤ : SimpleGraph (Fin 4)).lineGraph where
  toEquiv := Equiv.ofBijective k4EdgeFromAxis k4EdgeFromAxis_bijective
  map_rel_iff' := by intro a b;exact k4EdgeFromAxis_adj a b

/-- A genuine positive case of the chordal line-graph theorem: the actual
line-graph clique realization of K4 is the actual Euclidean two-sphere. -/
noncomputable def k4LineCliqueSphereHomeomorph :
    geometricRealization (cliqueComplex (⊤ : SimpleGraph (Fin 4)).lineGraph) ≃ₜ EuclideanSphereModel 2 :=
  (realizationHomeomorphOfIso (cliqueComplexIsoOfGraphIso crossPolytopeTwoIsoK4LineGraph)).symm.trans
    (crossPolytopeSphereHomeomorph 2)

noncomputable def k4LineCliqueOneBouquetHomeomorph :
    geometricRealization (cliqueComplex (⊤ : SimpleGraph (Fin 4)).lineGraph) ≃ₜ SphereBouquetTwo 1 :=
  k4LineCliqueSphereHomeomorph.trans (sphereBouquetOneHomeomorph 2).symm

theorem k4LineClique_hasSphereBouquetModel :
    HasHomotopyModel SphereBouquetTwo (cliqueComplex (⊤ : SimpleGraph (Fin 4)).lineGraph) :=
  ⟨1,⟨k4LineCliqueOneBouquetHomeomorph.toHomotopyEquiv⟩⟩

end DaisyRips
