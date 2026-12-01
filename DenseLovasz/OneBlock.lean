/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-! Closing the one-block case, or any spanning simple path with
adjacent endpoints. -/
namespace DenseLovasz.OneBlock
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

theorem close_spanning_path (hOrder : 3 ≤ Fintype.card V)
    {a b : V} (P : G.Walk a b) (hP : P.IsPath)
    (hAll : ∀ v, v ∈ P.support) (hEdge : G.Adj b a) :
    G.IsHamiltonian := by
  classical
  let c : G.Walk b b := SimpleGraph.Walk.cons hEdge P
  have hHam : P.IsHamiltonian := hP.isHamiltonian_of_mem hAll
  have hLen := hHam.length_eq
  have hLength : 3 ≤ c.length := by
    change 3 ≤ P.length+1
    omega
  have hTail : c.tail = P.copy (by simp [c]) rfl := by simp [c]
  have hTailPath : c.tail.IsPath := by
    rw [hTail]
    simpa using hP
  have hC : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨hTailPath,hLength⟩
  have hTailHam : c.tail.IsHamiltonian := by
    apply hTailPath.isHamiltonian_of_mem
    intro v
    rw [hTail]
    simpa using hAll v
  intro _
  exact ⟨b,c,⟨hC,hTailHam⟩⟩

end DenseLovasz.OneBlock
