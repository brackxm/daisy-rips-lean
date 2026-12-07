/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Certificates.CorankThree.WeightedProfiles

namespace DaisyRips.CorankThreeCapTen

/-- Each recursive branch has a distinct pinned count, and the final
tail branch has no pinned count at its own weight. -/
theorem chambers_nodup (w r : ℕ) : (chambers w r).Nodup := by
  induction w using Nat.twoStepInduction generalizing r with
  | zero => simp [chambers]
  | one => simp [chambers]
  | more w _ ih =>
    cases w with
    | zero =>
      simp only [chambers]
      apply List.Nodup.append
      · apply List.nodup_range.map
        intro j k h
        have hcounts := congrArg Chamber.fixedCounts h
        change [(2, j)] = [(2, k)] at hcounts
        simpa using hcounts
      · simp
      · apply List.disjoint_left.mpr
        intro C hC htail
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hC
        have hcounts := congrArg Chamber.fixedCounts (List.mem_singleton.mp htail)
        change [(2, j)] = [] at hcounts
        simp at hcounts
    | succ w =>
      simp only [chambers]
      apply List.Nodup.append
      · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
        · intro j _
          apply (ih _).map
          rintro ⟨t, s, o, l⟩ ⟨t', s', o', l'⟩ h
          change Chamber.mk t s o ((w + 3, j) :: l) =
            Chamber.mk t' s' o' ((w + 3, j) :: l') at h
          simpa using h
        · apply List.nodup_range.imp
          intro j k hjk
          apply List.disjoint_left.mpr
          intro C hC hD
          obtain ⟨D, _, hD'⟩ := List.mem_map.mp hD
          obtain ⟨C', _, hC'⟩ := List.mem_map.mp hC
          have hcounts := congrArg Chamber.fixedCounts (hC'.trans hD'.symm)
          change (w + 3, j) :: C'.fixedCounts = (w + 3, k) :: D.fixedCounts at hcounts
          exact hjk (congrArg Prod.snd (List.cons.inj hcounts).1)
      · simp
      · apply List.disjoint_left.mpr
        intro C hC htail
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hC
        obtain ⟨D, _, rfl⟩ := List.mem_map.mp hj
        have hcounts := congrArg Chamber.fixedCounts (List.mem_singleton.mp htail)
        change (w + 3, j) :: D.fixedCounts = [] at hcounts
        simp at hcounts

end DaisyRips.CorankThreeCapTen

namespace DaisyRips.CorankThreeWeightedProfile

open CorankThreeCapTen (chambers_nodup)

theorem families_nodup (A : ℕ) : (families A).Nodup :=
  List.nodup_reverse.mpr (List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h))

theorem familyChambers_nodup (A f : ℕ) : (familyChambers A f).Nodup := by
  simp only [familyChambers]
  split
  · exact List.Nodup.filter _ (chambers_nodup _ _)
  split
  · simp
  · exact chambers_nodup _ _

/-- The gap enumeration has distinct rows at every cap. -/
theorem gapChambers_nodup (A : ℕ) : (gapChambers A).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro f _
    exact (familyChambers_nodup A f).map (fun _ _ h => congrArg Prod.snd h)
  · apply (families_nodup A).imp
    intro f g hfg
    apply List.disjoint_left.mpr
    intro row hf hg
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨D, _, he⟩ := List.mem_map.mp hg
    exact hfg (congrArg Prod.fst he).symm

end DaisyRips.CorankThreeWeightedProfile
