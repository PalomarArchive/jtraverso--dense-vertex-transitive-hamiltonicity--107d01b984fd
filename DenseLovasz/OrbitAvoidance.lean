/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-! Independent orbit-cover bound. No maximum-matching
construction and no import from the structural chain. -/
namespace DenseLovasz.OrbitAvoidance

open Finset
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

def Covers (G : SimpleGraph V) (F : Finset V) : Prop :=
  ∀ x y, G.Adj x y → x ∈ F ∨ y ∈ F

noncomputable def degree (G : SimpleGraph V) (x : V) : ℕ :=
  (univ.filter (G.Adj x)).card

/-- Every vertex cover of a positive-degree regular graph contains
at least half of the vertices. -/
theorem cover_half (H : SimpleGraph V) (d : ℕ) (hd : 0 < d)
    (hReg : ∀ x, degree H x = d) (F : Finset V) (hF : Covers H F) :
    Fintype.card V ≤ 2*F.card := by
  classical
  let bit : V → V → ℕ := fun x y => if H.Adj x y then 1 else 0
  have hRow (x : V) : (∑ y : V, bit x y) = d := by
    have hh := hReg x
    unfold degree at hh
    rw [card_filter] at hh
    exact hh
  have hSym (x y : V) : bit x y = bit y x := by
    simp [bit,H.adj_comm x y]
  have hZero (x : V) (hx : x ∈ Fᶜ) : (∑ y ∈ Fᶜ, bit x y) = 0 := by
    apply sum_eq_zero
    intro y hy
    have hNot : ¬ H.Adj x y := by
      intro h
      rcases hF x y h with h|h
      · exact (mem_compl.mp hx) h
      · exact (mem_compl.mp hy) h
    simp [bit,hNot]
  have hLeft : (∑ x ∈ Fᶜ, ∑ y ∈ F, bit x y) = Fᶜ.card*d := by
    calc
      _ = ∑ _x ∈ Fᶜ,d := by
        apply sum_congr rfl
        intro x hx
        have h := sum_add_sum_compl (f := bit x) F
        rw [hZero x hx,add_zero,hRow] at h
        exact h
      _ = _ := by simp
  have hRight : (∑ y ∈ F, ∑ x ∈ Fᶜ, bit x y) ≤ F.card*d := by
    calc
      _ ≤ ∑ _y ∈ F,d := by
        apply sum_le_sum
        intro y _
        calc
          _ = ∑ x ∈ Fᶜ, bit y x := sum_congr rfl (fun x _ => hSym x y)
          _ ≤ ∑ x : V, bit y x := sum_le_sum_of_subset (subset_univ _)
          _ = _ := hRow y
      _ = _ := by simp
  have hCompare : Fᶜ.card*d ≤ F.card*d := by
    rw [← hLeft,sum_comm]
    exact hRight
  have hComp := card_add_card_compl F
  by_contra! h
  have hlt : F.card < Fᶜ.card := by omega
  have hm := Nat.mul_lt_mul_of_pos_right hlt hd
  omega

/-- If H is covered by r transported copies of a graph E, and H is
positive-degree regular, no set of fewer than n/(2r) vertices can
cover E. The copies need not be disjoint. -/
theorem edge_avoiding {I : Type v} [Fintype I] [DecidableEq I]
    (H E : SimpleGraph V) (d : ℕ) (hd : 0 < d)
    (hReg : ∀ x, degree H x = d)
    (copies : I → SimpleGraph V) (e : I → Equiv.Perm V)
    (hUnion : ∀ x y, H.Adj x y → ∃ i, (copies i).Adj x y)
    (hPull : ∀ i x y, (copies i).Adj x y →
      E.Adj ((e i).symm x) ((e i).symm y))
    (F : Finset V) (hSize : 2*(Fintype.card I)*F.card < Fintype.card V) :
    ∃ x y, E.Adj x y ∧ x ∉ F ∧ y ∉ F := by
  classical
  by_contra hNo
  have hF : Covers E F := by
    intro x y h
    by_contra! hn
    exact hNo ⟨x,y,h,hn.1,hn.2⟩
  let U := (univ : Finset I).biUnion (fun i => F.map (e i).toEmbedding)
  have hU : Covers H U := by
    intro x y h
    obtain ⟨i,hi⟩ := hUnion x y h
    rcases hF _ _ (hPull i x y hi) with hx|hy
    · left
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr
        ⟨(e i).symm x,hx,(e i).apply_symm_apply x⟩⟩
    · right
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr
        ⟨(e i).symm y,hy,(e i).apply_symm_apply y⟩⟩
  have hCard : U.card ≤ (Fintype.card I)*F.card := by
    calc
      _ ≤ ∑ i : I,(F.map (e i).toEmbedding).card := card_biUnion_le
      _ = _ := by simp
  have hHalf := cover_half H d hd hReg U hU
  have hMul := Nat.mul_le_mul_left 2 hCard
  nlinarith only [hHalf,hMul,hSize]

/-- Every graph with a transitive action by graph automorphisms
and at least one edge is regular of positive degree. -/
theorem positive_regular_of_transitive (H : SimpleGraph V)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V,
      (∀ a b, H.Adj (e a) (e b) ↔ H.Adj a b) ∧ e x = y)
    (hEdge : ∃ x y, H.Adj x y) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, degree H x = d := by
  classical
  obtain ⟨x,y,hxy⟩ := hEdge
  let d := degree H x
  have hPos : 0 < d := by
    apply card_pos.mpr
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  refine ⟨d,hPos,?_⟩
  intro v
  obtain ⟨e,he,hvx⟩ := hTr v x
  change (univ.filter (H.Adj v)).card = (univ.filter (H.Adj x)).card
  apply card_bij (fun z _ => e z)
  · intro z hz
    have h := (he v z).mpr (mem_filter.mp hz).2
    rw [hvx] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  · intro a _ b _ h
    exact e.injective h
  · intro z hz
    refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply z⟩
    apply (he v (e.symm z)).mp
    rw [hvx,e.apply_symm_apply]
    exact (mem_filter.mp hz).2

end DenseLovasz.OrbitAvoidance
