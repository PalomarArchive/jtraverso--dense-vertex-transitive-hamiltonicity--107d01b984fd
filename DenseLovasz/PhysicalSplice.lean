/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.TwoRegular
public import DenseLovasz.CircuitFusion

@[expose] public section

/-! Physical splice of disjoint spanning paths and external matched
terminal edges. Use the actual walk subgraph (not the induced graph,
which could contain chords). -/
namespace DenseLovasz.PhysicalSplice
open Finset SimpleGraph CircuitFusion
open scoped Classical
universe u v w
variable {V : Type u} {T : Type v} {I : Type w}
variable [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- A simple path has just its predecessor/successor as possible
neighbors in its own walk subgraph. -/
theorem path_adj_index {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) (hP : P.IsPath) (j : ℕ) (hj : j ≤ P.length) (z : V) :
    P.toSubgraph.Adj (P.getVert j) z ↔
      (0 < j ∧ z = P.getVert (j-1)) ∨
      (j < P.length ∧ z = P.getVert (j+1)) := by
  constructor
  · intro h
    obtain ⟨k,he,hk⟩ := (P.toSubgraph_adj_iff).mp h
    rcases Sym2.eq_iff.mp he with h'|h'
    · have hkj : k = j := hP.getVert_injOn hk.le hj h'.1
      right
      subst k
      exact ⟨hk,h'.2.symm⟩
    · have hkj : k+1 = j := hP.getVert_injOn (show k+1 ≤ P.length by omega) hj h'.2
      left
      have heq : j-1 = k := by omega
      exact ⟨by omega,by rw [heq]; exact h'.1.symm⟩
  · rintro (⟨hpos,rfl⟩|⟨hlt,rfl⟩)
    · have hk : j-1 < P.length := by omega
      have he : j-1+1 = j := by omega
      have h := P.toSubgraph_adj_getVert hk
      rw [he] at h
      exact h.symm
    · exact P.toSubgraph_adj_getVert hlt

/-- All neighbors are exactly two distinct vertices. -/
theorem degree_two_of_neighbors (H : SimpleGraph V) [DecidableRel H.Adj]
    (x a b : V) (hne : a ≠ b)
    (h : ∀ z, H.Adj x z ↔ z = a ∨ z = b) :
    H.degree x = 2 := by
  classical
  have hEq : H.neighborFinset x = {a,b} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset,h z]
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hEq]
  simp [hne]

/-- The spanning physical graph consists of the selected path edges
and one actual external edge for each paired terminal. -/
def unionGraph (G : SimpleGraph V) (emb : T → V) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEmb : Function.Injective emb) (a b : I → T)
    (P : ∀ i, G.Walk (emb (a i)) (emb (b i))) : SimpleGraph V where
  Adj x y := (∃ i, (P i).toSubgraph.Adj x y) ∨
    ∃ t, x = emb t ∧ y = emb (e t)
  symm.symm x y h := by
    rcases h with ⟨i,hi⟩|⟨t,ht,ht'⟩
    · exact Or.inl ⟨i,hi.symm⟩
    · exact Or.inr ⟨e t,ht',by rw [he t]; exact ht⟩
  loopless.irrefl x h := by
    rcases h with ⟨i,hi⟩|⟨t,ht,ht'⟩
    · exact G.irrefl ((P i).toSubgraph.adj_sub hi)
    · exact heNo t (hEmb (ht'.symm.trans ht))

theorem union_le (G : SimpleGraph V) (emb : T → V) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEmb : Function.Injective emb) (a b : I → T)
    (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hExt : ∀ t, G.Adj (emb t) (emb (e t))) :
    unionGraph G emb e he heNo hEmb a b P ≤ G := by
  intro x y h
  rcases h with ⟨i,hi⟩|⟨t,rfl,rfl⟩
  · exact (P i).toSubgraph.adj_sub hi
  · exact hExt t

theorem degree_union (G : SimpleGraph V) (emb : T → V) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEmb : Function.Injective emb) (a b : I → T)
    (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hEnds : ∀ t, ∃ i, t = a i ∨ t = b i)
    (hPath : ∀ i, (P i).IsPath) (hLen : ∀ i, 0 < (P i).length)
    (hSep : ∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support)
    (hAll : ∀ v, ∃ i, v ∈ (P i).support)
    (hOutside : ∀ t i, emb t ∈ (P i).support → emb (e t) ∉ (P i).support) :
    ∀ v, let H := unionGraph G emb e he heNo hEmb a b P
      haveI : DecidableRel H.Adj := Classical.decRel _
      H.degree v = 2 := by
  classical
  let H := unionGraph G emb e he heNo hEmb a b P
  letI : DecidableRel H.Adj := Classical.decRel _
  intro v
  change H.degree v = 2
  obtain ⟨i,hi⟩ := hAll v
  obtain ⟨j,hjv,hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
  let W := P i
  have hUnique : ∀ k, v ∈ (P k).support → k = i := by
    intro k hk
    by_contra hne
    exact hSep k i hne hk hi
  have hTerm : ∀ t, emb t = v → t = a i ∨ t = b i := by
    intro t ht
    obtain ⟨k,hk⟩ := hEnds t
    have hMem : emb t ∈ (P k).support := by
      rcases hk with ht'|ht'
      · rw [ht']; exact (P k).start_mem_support
      · rw [ht']; exact (P k).end_mem_support
    rw [ht] at hMem
    have hki := hUnique k hMem
    simpa only [hki] using hk
  have hAdj : ∀ z, H.Adj v z ↔
      ((0 < j ∧ z = W.getVert (j-1)) ∨
        (j < W.length ∧ z = W.getVert (j+1))) ∨
      (∃ t, v = emb t ∧ z = emb (e t)) := by
    intro z
    constructor
    · intro h
      rcases h with ⟨k,hk⟩|h
      · have hki := hUnique k (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hk)
        subst k
        left
        apply (path_adj_index W (hPath i) j hj z).mp
        simpa only [W,hjv] using hk
      · exact Or.inr h
    · rintro (h|h)
      · left
        refine ⟨i,?_⟩
        have hh := (path_adj_index W (hPath i) j hj z).mpr h
        simpa only [W,hjv] using hh
      · exact Or.inr h
  have ha0 : W.getVert 0 = emb (a i) := W.getVert_zero
  have hbL : W.getVert W.length = emb (b i) := W.getVert_length
  have hPositive : 0 < W.length := hLen i
  by_cases h0 : j = 0
  · have hvA : v = emb (a i) := by rw [h0] at hjv; exact hjv.symm.trans ha0
    have hNext : W.getVert 1 ≠ emb (e (a i)) := by
      intro h
      apply hOutside (a i) i (P i).start_mem_support
      rw [← h]
      exact W.getVert_mem_support 1
    apply degree_two_of_neighbors H v (W.getVert 1) (emb (e (a i))) hNext
    intro z
    rw [hAdj z,h0]
    have hExternal : (∃ t, v = emb t ∧ z = emb (e t)) ↔ z = emb (e (a i)) := by
      constructor
      · rintro ⟨t,ht,hz⟩
        have hta : t = a i := hEmb (ht.symm.trans hvA)
        simpa only [hta] using hz
      · exact fun h => ⟨a i,hvA,h⟩
    rw [hExternal]
    simp [hPositive]
  by_cases hLast : j = W.length
  · have hvB : v = emb (b i) := by
      have hJ : W.getVert j = v := hjv
      rw [hLast] at hJ
      exact hJ.symm.trans hbL
    have hPrev : W.getVert (j-1) ≠ emb (e (b i)) := by
      intro h
      apply hOutside (b i) i (P i).end_mem_support
      rw [← h]
      exact W.getVert_mem_support (j-1)
    apply degree_two_of_neighbors H v (W.getVert (j-1)) (emb (e (b i))) hPrev
    intro z
    rw [hAdj z]
    have hExternal : (∃ t, v = emb t ∧ z = emb (e t)) ↔ z = emb (e (b i)) := by
      constructor
      · rintro ⟨t,ht,hz⟩
        have htb : t = b i := hEmb (ht.symm.trans hvB)
        simpa only [htb] using hz
      · exact fun h => ⟨b i,hvB,h⟩
    rw [hExternal]
    have hjpos : 0 < j := by omega
    have hNot : ¬ j < W.length := by omega
    simp [hjpos,hNot]
  · have hjpos : 0 < j := by omega
    have hjlt : j < W.length := by
      change j ≤ W.length at hj
      omega
    have hNoTerm : ∀ t, v ≠ emb t := by
      intro t ht
      rcases hTerm t ht.symm with hta|htb
      · have hh : W.getVert j = W.getVert 0 :=
          hjv.trans (ht.trans ((congrArg emb hta).trans ha0.symm))
        exact h0 ((hPath i).getVert_injOn hj (Nat.zero_le _) hh)
      · have hh : W.getVert j = W.getVert W.length :=
          hjv.trans (ht.trans ((congrArg emb htb).trans hbL.symm))
        exact hLast ((hPath i).getVert_injOn hj (show W.length ≤ (P i).length by rfl) hh)
    have hNe : W.getVert (j-1) ≠ W.getVert (j+1) := by
      intro h
      have heq := (hPath i).getVert_injOn
        (show j-1 ≤ W.length by omega) (show j+1 ≤ W.length by omega) h
      omega
    apply degree_two_of_neighbors H v (W.getVert (j-1)) (W.getVert (j+1)) hNe
    intro z
    rw [hAdj z]
    have hn : ¬ ∃ t, v = emb t ∧ z = emb (e t) := by
      rintro ⟨t,ht,_⟩
      exact hNoTerm t ht
    simp [hjpos,hjlt,hn]

/-- The cut characterization of a connected pair of involutions
implies actual connectivity of the physical spanning union. -/
theorem connected_union (G : SimpleGraph V) [Nonempty T]
    (emb : T → V) (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ t, e t ≠ t) (hEmb : Function.Injective emb)
    (a b : I → T) (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hPairs : ∀ i, p (a i) = b i)
    (hEnds : ∀ t, ∃ i, t = a i ∨ t = b i)
    (hAll : ∀ v, ∃ i, v ∈ (P i).support)
    (hCut : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ) :
    (unionGraph G emb e he heNo hEmb a b P).Connected := by
  classical
  let H := unionGraph G emb e he heNo hEmb a b P
  let t0 := Classical.choice ‹Nonempty T›
  have hAlong : ∀ i j, j ≤ (P i).length →
      H.Reachable (emb (a i)) ((P i).getVert j) := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [SimpleGraph.Walk.getVert_zero]
    | succ j ih =>
      intro hj
      have hEdge : H.Adj ((P i).getVert j) ((P i).getVert (j+1)) :=
        Or.inl ⟨i,(P i).toSubgraph_adj_getVert (by omega)⟩
      exact (ih (by omega)).trans hEdge.reachable
  have hPath : ∀ i, H.Reachable (emb (a i)) (emb (b i)) := by
    intro i
    have h := hAlong i (P i).length le_rfl
    rwa [SimpleGraph.Walk.getVert_length] at h
  have hExt : ∀ t, H.Reachable (emb t) (emb (e t)) := by
    intro t
    have h : H.Adj (emb t) (emb (e t)) := Or.inr ⟨t,rfl,rfl⟩
    exact h.reachable
  have hLocal : ∀ t, H.Reachable (emb t) (emb (p t)) := by
    intro t
    obtain ⟨i,hi⟩ := hEnds t
    rcases hi with hi|hi
    · rw [hi,hPairs i]
      exact hPath i
    · have hBack : p (b i) = a i := by rw [← hPairs i,hp (a i)]
      rw [hi,hBack]
      exact (hPath i).symm
  let S : Finset T := univ.filter fun t => H.Reachable (emb t0) (emb t)
  have hES : Closed e S := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).trans (hExt t)⟩
  have hPS : Closed p S := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).trans (hLocal t)⟩
  have ht0 : t0 ∈ S := mem_filter.mpr ⟨mem_univ _,⟨SimpleGraph.Walk.nil⟩⟩
  have hS : S = univ := by
    rcases hCut S hES hPS with h|h
    · rw [h] at ht0
      simp at ht0
    · exact h
  have hReach : ∀ v, H.Reachable (emb t0) v := by
    intro v
    obtain ⟨i,hi⟩ := hAll v
    obtain ⟨j,hjv,hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
    have ht : a i ∈ S := by rw [hS]; exact mem_univ _
    have h := (mem_filter.mp ht).2
    have hh := hAlong i j hj
    rw [hjv] at hh
    exact h.trans hh
  exact { preconnected := fun x y => (hReach x).symm.trans (hReach y)
          nonempty := ⟨emb t0⟩ }

/-- Physical splice theorem: once terminal matching and local path
routing have been supplied, the original host is Hamiltonian. -/
theorem hamiltonian_splice (G : SimpleGraph V) [Nonempty T]
    (emb : T → V) (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ t, e t ≠ t) (hEmb : Function.Injective emb)
    (a b : I → T) (P : ∀ i, G.Walk (emb (a i)) (emb (b i)))
    (hPairs : ∀ i, p (a i) = b i)
    (hEnds : ∀ t, ∃ i, t = a i ∨ t = b i)
    (hPath : ∀ i, (P i).IsPath) (hLen : ∀ i, 0 < (P i).length)
    (hSep : ∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support)
    (hAll : ∀ v, ∃ i, v ∈ (P i).support)
    (hExt : ∀ t, G.Adj (emb t) (emb (e t)))
    (hOutside : ∀ t i, emb t ∈ (P i).support → emb (e t) ∉ (P i).support)
    (hCut : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ) :
    G.IsHamiltonian := by
  classical
  let H := unionGraph G emb e he heNo hEmb a b P
  letI : DecidableRel H.Adj := Classical.decRel _
  have hConn : H.Connected := connected_union G emb e p he hp heNo hEmb a b P hPairs hEnds hAll hCut
  have hD : ∀ v, H.degree v = 2 := degree_union G emb e he heNo hEmb a b P hEnds hPath hLen hSep hAll hOutside
  exact (TwoRegular.hamiltonian_of_connected_two_regular H hConn hD).mono
    (union_le G emb e he heNo hEmb a b P hExt)

end DenseLovasz.PhysicalSplice
