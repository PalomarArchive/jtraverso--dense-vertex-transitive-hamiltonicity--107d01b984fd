/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.CellBridge
public import DenseLovasz.InvariantLabels
public import DenseLovasz.CoherentRefinement

@[expose] public section

/-! Actual coarse labels, their finite block carriers, and the
reference-stabilizer bridge. -/
namespace DenseLovasz.CoarseLabels

open Finset
open DenseLovasz.Refinement DenseLovasz.GlobalIslands
open DenseLovasz.CellOrbits DenseLovasz.InvariantLabels
open DenseLovasz.CoherentRefinement
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

abbrev Block (P : Setoid V) := ↥(blocks P)

noncomputable def blockLabel (P : Setoid V) (x : V) : Block P :=
  ⟨cell P x,cell_mem_blocks P x⟩

theorem blockLabel_mem (P : Setoid V) (x : V) :
    x ∈ (blockLabel P x).val := self_mem_cell P x

theorem label_iff_mem (P : Setoid V) (x : V) (b : Block P) :
    blockLabel P x = b ↔ x ∈ b.val := by
  constructor
  · intro h
    rw [← h]
    exact blockLabel_mem P x
  · intro hx
    apply Subtype.ext
    change cell P x = b.val
    exact ((mem_block_iff P b.property x).mp hx).symm

theorem blockLabel_surjective (P : Setoid V) :
    Function.Surjective (blockLabel P) := by
  intro b
  obtain ⟨x,hx⟩ := exists_cell_of_mem P b.property
  exact ⟨x,Subtype.ext hx⟩

theorem map_cell (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (e : Equiv.Perm V) (he : Aut G e) (x : V) :
    (cell P x).map e.toEmbedding = cell P (e x) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨y,hy,hey⟩ := mem_map.mp hv
    have hy' := (mem_cell P x y).mp hy
    apply (mem_cell P (e x) v).mpr
    have h := (hP e he x y).mpr hy'
    have hEq : e y = v := hey
    rwa [hEq] at h
  · intro hv
    refine mem_map.mpr ⟨e.symm v,?_,e.apply_symm_apply v⟩
    apply (mem_cell P x (e.symm v)).mpr
    apply (hP e he x (e.symm v)).mp
    simpa only [Equiv.apply_symm_apply] using (mem_cell P (e x) v).mp hv

theorem blocks_preserved (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) : Preserved G (blocks P) := by
  intro e he b hb
  obtain ⟨x,hx⟩ := exists_cell_of_mem P hb
  rw [← hx,map_cell G P hP e he]
  exact cell_mem_blocks P (e x)

theorem blockLabel_invariant (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) : InvariantLabel G (blockLabel P) := by
  intro e he
  let s := cellPerm G (blocks P) (blocks_preserved G P hP) e he
  refine ⟨s,he,?_⟩
  intro x
  apply Subtype.ext
  change cell P (e x) = (cell P x).map e.toEmbedding
  exact (map_cell G P hP e he x).symm

/-- A coarse block as its actual finite induced graph. -/
noncomputable def blockHost (G : SimpleGraph V) (P : Setoid V) (b : Block P) :
    SimpleGraph ↥b.val where
  Adj x y := G.Adj x.val y.val
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := G.irrefl h

theorem blockHost_at_label (G : SimpleGraph V) (P : Setoid V) (x : V) :
    blockHost G P (blockLabel P x) = CellBridge.cellGraph G P x := rfl

/-- Transport of actual local vertex carriers by an original
automorphism and its induced permutation on coarse labels. -/
def blockEquiv {G : SimpleGraph V} {P : Setoid V}
    (e : Equiv.Perm V) (s : Equiv.Perm (Block P))
    (he : Lift G (blockLabel P) e s) (a b : Block P) (hab : s a = b) :
    ↥a.val ≃ ↥b.val where
  toFun x := ⟨e x.val,by
    apply (label_iff_mem P (e x.val) b).mp
    rw [he.2 x.val,(label_iff_mem P x.val a).mpr x.property,hab]⟩
  invFun y := ⟨e.symm y.val,by
    apply (label_iff_mem P (e.symm y.val) a).mp
    apply s.injective
    rw [← he.2 (e.symm y.val),Equiv.apply_symm_apply,
      (label_iff_mem P y.val b).mpr y.property,hab]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

theorem blockEquiv_adj {G : SimpleGraph V} {P : Setoid V}
    (e : Equiv.Perm V) (s : Equiv.Perm (Block P))
    (he : Lift G (blockLabel P) e s) (a b : Block P) (hab : s a = b)
    (x y : ↥a.val) :
    (blockHost G P b).Adj (blockEquiv e s he a b hab x)
      (blockEquiv e s he a b hab y) ↔ (blockHost G P a).Adj x y :=
  he.1 x.val y.val

/-- Extend a reference cut outside its block arbitrarily; outside
values will never be used in the actual transported refinement. -/
noncomputable def liftColor (P : Setoid V) (b : Block P)
    (c : ↥b.val → Bool) (x : V) : Bool :=
  if h : x ∈ b.val then c ⟨x,h⟩ else false

theorem liftColor_at (P : Setoid V) (b : Block P)
    (c : ↥b.val → Bool) (x : ↥b.val) :
    liftColor P b c x.val = c x := by
  simp [liftColor,x.property]

/-- The reference cut is invariant under all automorphisms of its
induced graph. The canonical cut satisfies this with its
relabel bit (the same Boolean operation as flipBit). -/
def LocalCutInvariant (G : SimpleGraph V) (P : Setoid V) (b : Block P)
    (c : ↥b.val → Bool) : Prop :=
  ∀ e : Equiv.Perm ↥b.val,
    (∀ x y, (blockHost G P b).Adj (e x) (e y) ↔ (blockHost G P b).Adj x y) →
    ∃ i : Bool, ∀ x, c (e x) = flipBit i (c x)

theorem reference_stabilizer (G : SimpleGraph V) (P : Setoid V)
    (b0 : Block P) (c : ↥b0.val → Bool)
    (hC : LocalCutInvariant G P b0 c)
    (e : Equiv.Perm V) (s : Equiv.Perm (Block P))
    (he : Lift G (blockLabel P) e s) (hs : s b0 = b0) :
    ∃ i : Bool, ∀ x : V, blockLabel P x = b0 →
      liftColor P b0 c (e x) = flipBit i (liftColor P b0 c x) := by
  let E := blockEquiv e s he b0 b0 hs
  obtain ⟨i,hi⟩ := hC E (blockEquiv_adj e s he b0 b0 hs)
  refine ⟨i,?_⟩
  intro x hx
  let v : ↥b0.val := ⟨x,(label_iff_mem P x b0).mp hx⟩
  have h := hi v
  calc
    liftColor P b0 c (e x) = c (E v) := liftColor_at P b0 c (E v)
    _ = flipBit i (c v) := h
    _ = flipBit i (liftColor P b0 c x) := congrArg (flipBit i) (liftColor_at P b0 c v).symm

/-- The actual structural partition has a coherent fine label
whenever a single reference block has a canonical two-sided cut. -/
theorem actual_coherent_refinement (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (hTr : Transitive G) (b0 : Block P)
    (c : ↥b0.val → Bool) (hC : LocalCutInvariant G P b0 c)
    (hBoth : ∀ i : Bool, ∃ x : ↥b0.val, c x = i) :
    ∃ D : Transport G (blockLabel P) b0,
      Function.Surjective (fine D (liftColor P b0 c)) ∧
      ∀ e : Equiv.Perm V, Aut G e →
        ∃ t : Equiv.Perm (Block P × Bool),
          Lift G (fine D (liftColor P b0 c)) e t ∧
          ∀ a b, (t a).1 = (t b).1 ↔ a.1 = b.1 := by
  apply exists_coherent_refinement G (blockLabel P) b0
    (blockLabel_surjective P) hTr (blockLabel_invariant G P hP) (liftColor P b0 c)
  · intro i
    obtain ⟨x,hx⟩ := hBoth i
    exact ⟨x.val,(label_iff_mem P x.val b0).mpr x.property,
      (liftColor_at P b0 c x).trans hx⟩
  · exact reference_stabilizer G P b0 c hC

end DenseLovasz.CoarseLabels
