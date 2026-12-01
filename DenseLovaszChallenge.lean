/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Real.Basic

@[expose] public section

/-! Challenge statements: Christofides–Hladký–Máthé, Hamilton cycles in dense
vertex-transitive graphs (J. Combin. Theory Ser. B 109 (2014), Theorem 2), and its
Hamilton-path corollary (the dense case of Lovász's question). Only Mathlib imports;
the solution module `DenseLovaszEngine` does not import this file. -/

namespace DenseLovasz.GlobalIslands

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def IsAut (G : SimpleGraph V) (e : Equiv.Perm V) : Prop :=
  ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y

def Transitive (G : SimpleGraph V) : Prop :=
  ∀ x y : V, ∃ e : Equiv.Perm V, IsAut G e ∧ e x = y

end DenseLovasz.GlobalIslands

namespace DenseLovaszEngine

open DenseLovasz.GlobalIslands
universe u

/-- Christofides–Hladký–Máthé: sufficiently large connected
vertex-transitive graphs of fixed positive density are Hamiltonian. -/
theorem chm_dense_mathlib (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ N : ℕ, 3 ≤ N ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) [DecidableRel G.Adj],
        N ≤ Fintype.card W → G.Connected → Transitive G →
        (∀ v, alpha*(Fintype.card W : ℝ) ≤ (G.degree v : ℝ)) →
        G.IsHamiltonian := by
  sorry

/-- Dense case of the Lovasz Hamilton-path conjecture. -/
theorem lovasz_dense_mathlib (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) [DecidableRel G.Adj],
        N ≤ Fintype.card W → G.Connected → Transitive G →
        (∀ v, alpha*(Fintype.card W : ℝ) ≤ (G.degree v : ℝ)) →
        ∃ a b : W, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end DenseLovaszEngine
