/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.Refinement

@[expose] public section

/-! Actual refinement operation on a finite graph and its exact local
degree loss. -/
namespace DenseLovasz.IslandStep
open Finset Islands Refinement
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restrict edges to the cells of a setoid, retaining the ambient vertex type. -/
def inside (G : SimpleGraph V) (P : Setoid V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ P.r x y
  symm.symm _ _ h := ⟨h.1.symm,P.iseqv.symm h.2⟩
  loopless.irrefl _ h := G.irrefl h.1

theorem degree_inside (G : SimpleGraph V) (P : Setoid V) (x : V) :
    vertexDegree (inside G P) x =
      ((univ.filter (G.Adj x)).filter fun y => y ∈ cell P x).card := by
  classical
  have he : (univ.filter ((inside G P).Adj x)) =
      ((univ.filter (G.Adj x)).filter fun y => y ∈ cell P x) := by
    apply Finset.ext
    intro y
    constructor
    · intro hy
      have h : (inside G P).Adj x y := (Finset.mem_filter.mp hy).2
      change G.Adj x y ∧ P.r x y at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,h.1⟩,
        (mem_cell P x y).mpr h.2⟩
    · intro hy
      have h := Finset.mem_filter.mp hy
      have hadj : G.Adj x y := (Finset.mem_filter.mp h.1).2
      have hrel : P.r x y := (mem_cell P x y).mp h.2
      exact Finset.mem_filter.mpr ⟨mem_univ _,show (inside G P).Adj x y from ⟨hadj,hrel⟩⟩
  exact congrArg Finset.card he

/-- Cut separating an old cell from all other cells has zero crossing degree. -/
theorem low_old_cell_cut (G : SimpleGraph V) (P : Setoid V) (l : ℕ) (x : V) :
    LowCut (inside G P) l (fun y => decide (P.r x y)) := by
  classical
  intro v
  have hEmpty : crossSet (inside G P) (fun y => decide (P.r x y)) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have he := (mem_filter.mp hw).2
    have hrel : P.r v w := he.1.2
    have hiff : P.r x v ↔ P.r x w :=
      ⟨fun h => P.iseqv.trans h hrel,
        fun h => P.iseqv.trans h (P.iseqv.symm hrel)⟩
    exact he.2 (by simp [hiff])
  simp [crossDegree,hEmpty]

/-- Refinement by islands is canonical; no representatives or ordering of cuts. -/
def next (G : SimpleGraph V) (P : Setoid V) (l : ℕ) : Setoid V :=
  islandSetoid (inside G P) l

theorem next_refines (G : SimpleGraph V) (P : Setoid V) (l : ℕ) :
    Refines (next G P l) P := by
  classical
  intro x y h
  change SameIsland (inside G P) l x y at h
  have hEq := h (fun v => decide (P.r x v)) (low_old_cell_cut G P l x)
  have hx : P.r x x := P.iseqv.refl x
  simpa [hx] using hEq.symm

theorem next_cell (G : SimpleGraph V) (P : Setoid V) (l : ℕ) (x : V) :
    cell (next G P l) x = island (inside G P) l x := rfl

/-- In a refinement, each vertex loses at most l per extra global block. -/
theorem next_degree_loss (G : SimpleGraph V) (P : Setoid V) (l : ℕ) (x : V) :
    vertexDegree (inside G P) x ≤
      vertexDegree (inside G (next G P l)) x +
      ((blocks (next G P l)).card - (blocks P).card)*l := by
  classical
  let Q := next G P l
  let T := univ.filter (G.Adj x)
  have hRef : Refines Q P := next_refines G P l
  rw [degree_inside,degree_inside]
  apply fiber_loss P Q hRef x T l
  intro C hC hNe
  have hBlock : C ∈ blocks Q := (mem_filter.mp hC).1
  have hSub : C ⊆ cell P x := (mem_filter.mp hC).2
  obtain ⟨y,hy⟩ := exists_cell_of_mem Q hBlock
  have hxC : x ∉ C := fun hx => hNe ((mem_block_iff Q hBlock x).mp hx)
  have hI : C = island (inside G P) l y := by
    rw [← hy]
    exact next_cell G P l y
  have hExternal := external_degree_le (inside G P) l y x
    (show x ∉ island (inside G P) l y by rwa [← hI])
  have hFilt : (T.filter fun v => v ∈ C) ⊆ C.filter ((inside G P).Adj x) := by
    intro v hv
    have hc := (mem_filter.mp hv).2
    have ha := (mem_filter.mp (mem_filter.mp hv).1).2
    exact mem_filter.mpr ⟨hc,ha,(mem_cell P x v).mp (hSub hc)⟩
  apply (card_le_card hFilt).trans
  rwa [hI]

/-- A nontrivial split is detected by strict increase of block count. -/
theorem next_strict (G : SimpleGraph V) (P : Setoid V) (l : ℕ)
    (x y : V) (hxy : P.r x y)
    (hn : ¬ (next G P l).r x y) :
    (blocks P).card < (blocks (next G P l)).card :=
  strict_refinement_card P _ (next_refines G P l) x y hxy hn

end DenseLovasz.IslandStep
