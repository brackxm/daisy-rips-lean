/-
Copyright 2026 Michael Brackx
SPDX-License-Identifier: Apache-2.0
-/

import DaisyRips.Combinatorics.ChordalPaths
import Mathlib.Order.Minimal

open SimpleGraph

namespace DaisyRips

/-- Actual reachability by a walk all of whose vertices avoid the forbidden
set. Endpoints are included in the support condition. -/
def ReachableAvoiding {V : Type*} (G : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ x ∈ p.support, x ∉ S

/-- A vertex separator keeps its two endpoints and removes all walks between
them. Minimality below is actual inclusion-minimality of this predicate. -/
def IsVertexSeparator {V : Type*} (G : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  a ∉ S ∧ b ∉ S ∧ ¬ ReachableAvoiding G S a b

theorem ReachableAvoiding.source_notMem {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b : V} (h : ReachableAvoiding G S a b) : a ∉ S := by
  obtain ⟨p, hp⟩ := h
  exact hp a p.start_mem_support

theorem ReachableAvoiding.target_notMem {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b : V} (h : ReachableAvoiding G S a b) : b ∉ S := by
  obtain ⟨p, hp⟩ := h
  exact hp b p.end_mem_support

theorem ReachableAvoiding.refl {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a : V} (ha : a ∉ S) : ReachableAvoiding G S a a := by
  refine ⟨SimpleGraph.Walk.nil, ?_⟩
  intro x hx
  have hxa : x = a := by simpa using hx
  simpa [hxa] using ha

theorem ReachableAvoiding.symm {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b : V} (h : ReachableAvoiding G S a b) :
    ReachableAvoiding G S b a := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, ?_⟩
  intro x hx
  exact hp x (by simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hx)

theorem ReachableAvoiding.trans {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b c : V} (hab : ReachableAvoiding G S a b)
    (hbc : ReachableAvoiding G S b c) : ReachableAvoiding G S a c := by
  obtain ⟨p, hp⟩ := hab
  obtain ⟨q, hq⟩ := hbc
  refine ⟨p.append q, ?_⟩
  intro x hx
  rcases (p.mem_support_append_iff q).mp hx with hx | hx
  · exact hp x hx
  · exact hq x hx

/-- Shrinking a forbidden set preserves every avoiding walk. -/
theorem ReachableAvoiding.mono {V : Type*} {G : SimpleGraph V}
    {S T : Set V} {a b : V} (h : ReachableAvoiding G S a b) (hTS : T ⊆ S) :
    ReachableAvoiding G T a b := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun x hx hT => hp x hx (hTS hT)⟩

theorem ReachableAvoiding.extend {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a x y : V} (h : ReachableAvoiding G S a x)
    (hxy : G.Adj x y) (hy : y ∉ S) : ReachableAvoiding G S a y := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.concat hxy, ?_⟩
  intro z hz
  simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hp z hz
  · exact hy

/-- Adjacency closure restricted to an allowed set propagates along every
actual walk whose support is contained in that allowed set. -/
theorem walk_end_mem_of_adj_closed_on {V : Type*} {G : SimpleGraph V}
    (P A : Set V)
    (hstep : ∀ ⦃x y⦄, x ∈ P → y ∈ A → G.Adj x y → y ∈ P)
    {a b : V} (p : G.Walk a b)
    (hallowed : ∀ x ∈ p.support, x ∈ A) (ha : a ∈ P) : b ∈ P := by
  revert hallowed ha
  induction p with
  | nil => intro _ ha; exact ha
  | @cons x y z hxy p ih =>
    intro hallowed ha
    have hsub : ∀ w ∈ p.support, w ∈ A := by
      intro w hw
      apply hallowed w
      simpa only [SimpleGraph.Walk.support_cons] using List.mem_cons_of_mem x hw
    exact ih hsub (hstep ha (hsub y p.start_mem_support) hxy)

/-- An adjacency-closed vertex set contains every vertex reachable from one
of its members. -/
theorem reachable_mem_of_adj_closed {V : Type*} {G : SimpleGraph V}
    (P : Set V) (hstep : ∀ ⦃x y⦄, x ∈ P → G.Adj x y → y ∈ P)
    {a b : V} (ha : a ∈ P) (hab : G.Reachable a b) : b ∈ P := by
  obtain ⟨p⟩ := hab
  exact walk_end_mem_of_adj_closed_on P Set.univ
    (fun {_x _y} hx _ hxy => hstep hx hxy) p (by intro x hx; trivial) ha

/-- The two endpoint regions of a separator are disjoint. -/
theorem avoidingRegions_disjoint {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b : V} (hsep : ¬ ReachableAvoiding G S a b) :
    Disjoint {x | ReachableAvoiding G S a x} {x | ReachableAvoiding G S b x} := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact hsep (hx.trans hy.symm)

/-- There is no edge between the two endpoint regions after deletion. -/
theorem avoidingRegions_not_adj {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b x y : V} (hsep : ¬ ReachableAvoiding G S a b)
    (hx : ReachableAvoiding G S a x) (hy : ReachableAvoiding G S b y) : ¬ G.Adj x y := by
  intro hxy
  exact hsep ((hx.extend hxy hy.target_notMem).trans hy.symm)

/-- If restoring one deleted vertex reconnects the endpoints, that vertex has
an actual neighbor in the first endpoint's original avoiding region. -/
theorem restoredVertex_has_region_neighbor {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b s : V} (ha : a ∉ S)
    (hsep : ¬ ReachableAvoiding G S a b)
    (hrest : ReachableAvoiding G (S \ {s}) a b) :
    ∃ x, ReachableAvoiding G S a x ∧ G.Adj x s := by
  classical
  by_contra hnone
  push Not at hnone
  have hstep : ∀ ⦃x y⦄, ReachableAvoiding G S a x → y ∉ S \ {s} →
      G.Adj x y → ReachableAvoiding G S a y := by
    intro x y hx hy hxy
    by_cases hyS : y ∈ S
    · have hys : y = s := by
        by_contra hne
        exact hy ⟨hyS, by simpa only [Set.mem_singleton_iff] using hne⟩
      subst y
      exact False.elim (hnone x hx hxy)
    · exact hx.extend hxy hyS
  obtain ⟨p, hp⟩ := hrest
  exact hsep (walk_end_mem_of_adj_closed_on
    {x | ReachableAvoiding G S a x} (S \ {s})ᶜ hstep p hp
    (ReachableAvoiding.refl ha))

/-- Genuine inclusion-minimality forces reconnection after restoring every
individual separator vertex. No separator-clique assumption is used. -/
theorem minimalSeparator_restores_vertex {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b s : V}
    (hmin : Minimal (fun T => IsVertexSeparator G T a b) S) (hs : s ∈ S) :
    ReachableAvoiding G (S \ {s}) a b := by
  classical
  have hsep : IsVertexSeparator G S a b := hmin.prop
  by_contra hrest
  have hsub : IsVertexSeparator G (S \ {s}) a b :=
    ⟨fun h => hsep.1 h.1, fun h => hsep.2.1 h.1, hrest⟩
  exact (hmin.notMem_of_prop_sdiff_singleton hsub) hs

/-- Every minimal separator vertex has neighbors in both original endpoint
regions, with all witnesses furnished by actual avoiding walks. -/
theorem minimalSeparator_endpoint_neighbors {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b s : V}
    (hmin : Minimal (fun T => IsVertexSeparator G T a b) S) (hs : s ∈ S) :
    (∃ x, ReachableAvoiding G S a x ∧ G.Adj s x) ∧
      (∃ y, ReachableAvoiding G S b y ∧ G.Adj s y) := by
  have hsep : IsVertexSeparator G S a b := hmin.prop
  have hrest := minimalSeparator_restores_vertex hmin hs
  obtain ⟨x, hx, hxs⟩ := restoredVertex_has_region_neighbor hsep.1 hsep.2.2 hrest
  have hnot : ¬ ReachableAvoiding G S b a := fun h => hsep.2.2 h.symm
  obtain ⟨y, hy, hys⟩ := restoredVertex_has_region_neighbor hsep.2.1 hnot hrest.symm
  exact ⟨⟨x, hx, hxs.symm⟩, ⟨y, hy, hys.symm⟩⟩

/-- Adjacency closure propagates not just to the endpoint but to every
vertex of an allowed walk, by applying endpoint closure to each prefix. -/
theorem walk_support_mem_of_adj_closed_on {V : Type*} {G : SimpleGraph V}
    (P A : Set V)
    (hstep : ∀ ⦃x y⦄, x ∈ P → y ∈ A → G.Adj x y → y ∈ P)
    {a b : V} (p : G.Walk a b)
    (hallowed : ∀ x ∈ p.support, x ∈ A) (ha : a ∈ P) :
    ∀ x ∈ p.support, x ∈ P := by
  classical
  intro x hx
  exact walk_end_mem_of_adj_closed_on P A hstep (p.takeUntil x hx)
    (fun y hy => hallowed y (p.support_takeUntil_subset_support hx hy)) ha

/-- Two separator vertices meeting the same avoiding region admit an actual
ambient chordless path whose interior remains in that region. Shortestness
is chosen only in the induced region-plus-endpoints graph. -/
theorem exists_chordlessPath_in_avoidingRegion {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a s t : V}
    (hs : ∃ x, ReachableAvoiding G S a x ∧ G.Adj s x)
    (ht : ∃ y, ReachableAvoiding G S a y ∧ G.Adj t y) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.IsChordless ∧
      ∀ z ∈ p.support, z ≠ s → z ≠ t → ReachableAvoiding G S a z := by
  classical
  obtain ⟨x, hax, hsx⟩ := hs
  obtain ⟨y, hay, hty⟩ := ht
  obtain ⟨w, hw⟩ := hax.symm.trans hay
  have hwRegion : ∀ z ∈ w.support, ReachableAvoiding G S a z :=
    walk_support_mem_of_adj_closed_on
      {z | ReachableAvoiding G S a z} Sᶜ
      (fun {_u _v} hu hv huv => hu.extend huv hv) w hw hax
  let U : Set V := {z | ReachableAvoiding G S a z ∨ z = s ∨ z = t}
  let w0 : G.Walk s t := SimpleGraph.Walk.cons hsx (w.concat hty.symm)
  have hw0 : ∀ z ∈ w0.support, z ∈ U := by
    intro z hz
    change z ∈ (SimpleGraph.Walk.cons hsx (w.concat hty.symm)).support at hz
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    change ReachableAvoiding G S a z ∨ z = s ∨ z = t
    rcases hz with hz | hz | hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inl (hwRegion z hz)
    · exact Or.inr (Or.inr hz)
  have hsU : s ∈ U := Or.inr (Or.inl rfl)
  have htU : t ∈ U := Or.inr (Or.inr rfl)
  let sU : U := ⟨s, hsU⟩
  let tU : U := ⟨t, htU⟩
  have hr : (G.induce U).Reachable sU tU := ⟨w0.induce U hw0⟩
  obtain ⟨q, hqp, hqc, _⟩ := exists_chordlessPath_of_reachable hr
  let e : G.induce U ↪g G := SimpleGraph.Embedding.induce U
  refine ⟨q.map e.toHom, ?_, chordlessWalk_map_embedding e hqc, ?_⟩
  · exact (SimpleGraph.Walk.isPath_map_iff_of_injective e.injective).mpr hqp
  · intro z hz hzs hzt
    change z ∈ (q.map e.toHom).support at hz
    rw [SimpleGraph.Walk.support_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    rcases w.2 with h | h | h
    · exact h
    · exact False.elim (hzs h)
    · exact False.elim (hzt h)

private theorem path_start_notMem_tail {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) : u ∉ p.support.tail := by
  have h : (u :: p.support.tail).Nodup := by
    rw [p.cons_tail_support]
    exact hp.support_nodup
  exact (List.nodup_cons.mp h).1

/-- Opposite avoiding regions give a chordless actual cycle through two
nonadjacent separator vertices. This is proved from the supplied paths,
not by assuming an induced-cycle obstruction as a new premise. -/
private theorem cycle_from_avoidingRegions {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b s t : V} {p q : G.Walk s t}
    (hsep : ¬ ReachableAvoiding G S a b)
    (hst : s ≠ t) (hnot : ¬ G.Adj s t)
    (hpp : p.IsPath) (hqp : q.IsPath)
    (hpc : p.IsChordless) (hqc : q.IsChordless)
    (hpRegion : ∀ z ∈ p.support, z ≠ s → z ≠ t → ReachableAvoiding G S a z)
    (hqRegion : ∀ z ∈ q.support, z ≠ s → z ≠ t → ReachableAvoiding G S b z) :
    (p.append q.reverse).IsCycle ∧ (p.append q.reverse).IsChordless ∧
      4 ≤ (p.append q.reverse).length := by
  have hlength (w : G.Walk s t) : 2 ≤ w.length := by
    by_contra h
    have hz : w.length = 0 ∨ w.length = 1 := by omega
    rcases hz with hz | hz
    · exact hst (SimpleGraph.Walk.eq_of_length_eq_zero (p := w) hz)
    · exact hnot (SimpleGraph.Walk.adj_of_length_eq_one (p := w) hz)
  have hdisj : p.support.tail.Disjoint q.reverse.support.tail := by
    rw [List.disjoint_left]
    intro z hzp hzq
    have hzs : z ≠ s := by
      intro h
      subst z
      exact path_start_notMem_tail p hpp hzp
    have hzt : z ≠ t := by
      intro h
      subst z
      exact path_start_notMem_tail q.reverse hqp.reverse hzq
    have hzp' : z ∈ p.support := List.mem_of_mem_tail hzp
    have hzq' : z ∈ q.support := by
      have h := List.mem_of_mem_tail hzq
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using h
    exact hsep ((hpRegion z hzp' hzs hzt).trans (hqRegion z hzq' hzs hzt).symm)
  have hpTwo := hlength p
  have hqTwo := hlength q
  have hcycle : (p.append q.reverse).IsCycle :=
    hpp.isCycle_append hqp.reverse hdisj (Or.inl (by omega))
  have hcross (x y : V) (hx : x ∈ p.support) (hy : y ∈ q.support)
      (hxy : G.Adj x y) :
      s(x, y) ∈ p.edges ∨ s(x, y) ∈ q.edges := by
    by_cases hxs : x = s
    · subst x
      exact Or.inr (hqc.mem_edges q.start_mem_support hy hxy)
    by_cases hxt : x = t
    · subst x
      exact Or.inr (hqc.mem_edges q.end_mem_support hy hxy)
    by_cases hys : y = s
    · subst y
      exact Or.inl (hpc.mem_edges hx p.start_mem_support hxy)
    by_cases hyt : y = t
    · subst y
      exact Or.inl (hpc.mem_edges hx p.end_mem_support hxy)
    exact False.elim (avoidingRegions_not_adj hsep
      (hpRegion x hx hxs hxt) (hqRegion y hy hys hyt) hxy)
  have hchord : (p.append q.reverse).IsChordless := by
    apply SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr
    intro x y hx hy hxy
    have hx' := (p.mem_support_append_iff q.reverse).mp hx
    have hy' := (p.mem_support_append_iff q.reverse).mp hy
    simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx' hy'
    have hedge : s(x, y) ∈ p.edges ∨ s(x, y) ∈ q.edges := by
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact Or.inl (hpc.mem_edges hx' hy' hxy)
      · exact hcross x y hx' hy' hxy
      · simpa only [Sym2.eq_swap] using hcross y x hy' hx' hxy.symm
      · exact Or.inr (hqc.mem_edges hx' hy' hxy)
    simpa only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] using hedge
  have hbound : 4 ≤ (p.append q.reverse).length := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  exact ⟨hcycle, hchord, hbound⟩

/-- Every inclusion-minimal separator of a chordal graph is a clique. The
hypothesis is genuine minimality of an actual separation property; the
clique conclusion is derived by constructing the forbidden induced cycle. -/
theorem IsChordal.minimalSeparator_isClique {V : Type*} {G : SimpleGraph V}
    (hG : IsChordal G) {S : Set V} {a b : V}
    (hmin : Minimal (fun T => IsVertexSeparator G T a b) S) : G.IsClique S := by
  intro s hs t ht hst
  by_contra hnot
  obtain ⟨hsA, hsB⟩ := minimalSeparator_endpoint_neighbors hmin hs
  obtain ⟨htA, htB⟩ := minimalSeparator_endpoint_neighbors hmin ht
  obtain ⟨p, hpp, hpc, hpRegion⟩ :=
    exists_chordlessPath_in_avoidingRegion hsA htA
  obtain ⟨q, hqp, hqc, hqRegion⟩ :=
    exists_chordlessPath_in_avoidingRegion hsB htB
  have hsep : ¬ ReachableAvoiding G S a b :=
    (show IsVertexSeparator G S a b from hmin.prop).2.2
  obtain ⟨hcycle, hchord, hbound⟩ :=
    cycle_from_avoidingRegions hsep hst hnot hpp hqp hpc hqc hpRegion hqRegion
  exact hG _ hbound (chordlessCycle_isIndContained hcycle hchord hbound)

end DaisyRips
