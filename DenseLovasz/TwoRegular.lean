/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-! A connected finite 2-regular graph is Hamiltonian. Independent
physical-splice target: no Euler tour, circuit enumeration, or
unverified Hamiltonicity axiom. -/
namespace DenseLovasz.TwoRegular

open Finset
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Two distinct known neighbors exhaust the neighborhood when the
degree is two. -/
theorem two_neighbors {v a b : V} (hd : H.degree v = 2)
    (ha : H.Adj v a) (hb : H.Adj v b) (hab : a ≠ b) :
    H.neighborFinset v = {a,b} := by
  classical
  have hSub : ({a,b} : Finset V) ⊆ H.neighborFinset v := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact by simpa only [SimpleGraph.mem_neighborFinset] using ha
    · exact by simpa only [SimpleGraph.mem_neighborFinset] using hb
  have hCard : ({a,b} : Finset V).card = (H.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hd]
    simp [hab]
  exact (Finset.eq_of_subset_of_card_le hSub hCard.ge).symm

/-- A cycle in a 2-regular graph is closed under adjacency. Rotate
the cycle to the vertex in question; the next and previous vertices
are distinct neighbors and both are on the cycle. -/
theorem cycle_support_closed (hD : ∀ v, H.degree v = 2)
    {root : V} (c : H.Walk root root) (hc : c.IsCycle)
    {v w : V} (hv : v ∈ c.support) (hvw : H.Adj v w) :
    w ∈ c.support := by
  classical
  let q := c.rotate v hv
  have hq : q.IsCycle := hc.rotate hv
  have hA : H.Adj v q.snd := q.adj_snd hq.not_nil
  have hB : H.Adj v q.penultimate := (q.adj_penultimate hq.not_nil).symm
  have hNe : q.snd ≠ q.penultimate := hq.snd_ne_penultimate
  have hNeighbors := two_neighbors H (hD v) hA hB hNe
  have hw : w ∈ H.neighborFinset v := by simpa only [SimpleGraph.mem_neighborFinset] using hvw
  rw [hNeighbors] at hw
  simp only [mem_insert,mem_singleton] at hw
  have hqMem : w ∈ q.support := by
    rcases hw with hw|hw
    · rw [hw]
      exact List.mem_of_mem_tail (q.snd_mem_tail_support hq.not_nil)
    · rw [hw]
      exact List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq.not_nil)
  exact (c.mem_support_rotate_iff v hv).mp hqMem

/-- Adjacency-closed predicates propagate along any walk. -/
theorem propagate {P : V → Prop}
    (hP : ∀ x y, P x → H.Adj x y → P y)
    {x y : V} (p : H.Walk x y) (hx : P x) : P y := by
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih (hP _ _ hx h)

/-- The actual Mathlib Hamiltonian graph predicate, not a custom
condition about a putative tour. -/
theorem hamiltonian_of_connected_two_regular
    (hConn : H.Connected) (hD : ∀ v, H.degree v = 2) :
    H.IsHamiltonian := by
  classical
  intro hNotOne
  letI : Nonempty V := hConn.nonempty
  have hCardPos : 0 < Fintype.card V := Fintype.card_pos
  have hCard : 1 < Fintype.card V := by omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hCard
  have hCycle : ∃ x : V, ∃ c : H.Walk x x, c.IsCycle := by
    by_contra hNone
    have hAcyc : H.IsAcyclic := by
      intro x c hc
      exact hNone ⟨x,c,hc⟩
    have hTree : H.IsTree := ⟨hConn,hAcyc⟩
    obtain ⟨x,hx⟩ := hTree.exists_vert_degree_one_of_nontrivial
    have hd := hD x
    omega
  obtain ⟨x,c,hc⟩ := hCycle
  have hClosed : ∀ v w, v ∈ c.support → H.Adj v w → w ∈ c.support :=
    fun v w hv hw => cycle_support_closed H hD c hc hv hw
  have hAll : ∀ w, w ∈ c.support := by
    intro w
    obtain ⟨p⟩ := hConn.preconnected x w
    exact propagate H hClosed p c.start_mem_support
  have hTailAll : ∀ w, w ∈ c.tail.support := by
    intro w
    by_cases hw : w = x
    · rw [hw]
      exact c.tail.end_mem_support
    · rw [SimpleGraph.Walk.support_tail_of_not_nil c hc.not_nil]
      have hCons := SimpleGraph.Walk.cons_support_tail (p := c) hc.not_nil
      have hh := hAll w
      rw [← hCons, List.mem_cons] at hh
      rcases hh with h|h
      · exact False.elim (hw h)
      · rwa [SimpleGraph.Walk.support_tail_of_not_nil c hc.not_nil] at h
  exact ⟨x,c,⟨hc,hc.isPath_tail.isHamiltonian_of_mem hTailAll⟩⟩

end DenseLovasz.TwoRegular
