/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.CellOrbits

@[expose] public section

/-! Finite greedy selection of pairwise vertex-disjoint external edges.
Each ordered adjacent pair of cells supplies one request. -/
namespace DenseLovasz.ExternalEdges
open Finset CellOrbits
open scoped Classical
universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type w} [Fintype I] [DecidableEq I]

noncomputable def ends (f : I → V × V) (i : I) : Finset V :=
  {(f i).1,(f i).2}

noncomputable def used (S : Finset I) (f : I → V × V) : Finset V :=
  S.biUnion (ends f)

theorem ends_card_le (f : I → V × V) (i : I) : (ends f i).card ≤ 2 := by
  classical
  by_cases h : (f i).1 = (f i).2
  · simp [ends,h]
  · simp [ends,h]

theorem used_card_le (S : Finset I) (f : I → V × V) :
    (used S f).card ≤ 2*S.card := by
  classical
  calc
    _ ≤ ∑ i ∈ S,(ends f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S,2 := sum_le_sum fun i _ => ends_card_le f i
    _ = _ := by simp [Nat.mul_comm]

/-- No matching algorithm is needed once every bounded forbidden
set can be avoided. -/
theorem greedy [Nonempty V] (r : I → V → V → Prop)
    (hAvail : ∀ (i : I) (F : Finset V), F.card ≤ 2*Fintype.card I →
      ∃ x y, r i x y ∧ x ∉ F ∧ y ∉ F) :
    ∃ f : I → V × V, (∀ i, r i (f i).1 (f i).2) ∧
      ∀ i j, i ≠ j → Disjoint (ends f i) (ends f j) := by
  classical
  have hAll : ∀ S : Finset I, ∃ f : I → V × V,
      (∀ i ∈ S, r i (f i).1 (f i).2) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (ends f i) (ends f j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      let v := Classical.choice ‹Nonempty V›
      exact ⟨fun _ => (v,v),by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f,hR,hD⟩ := ih
      let F := used S f
      have hBudget : F.card ≤ 2*Fintype.card I :=
        (used_card_le S f).trans (Nat.mul_le_mul_left 2 (card_le_univ S))
      obtain ⟨x,y,hxy,hx,hy⟩ := hAvail i F hBudget
      let g := Function.update f i (x,y)
      have hgi : g i = (x,y) := by simp [g]
      have hgj (j : I) (hj : j ∈ S) : g j = f j := by
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        simp [g,hne]
      have hEndI : ends g i = {x,y} := by simp [ends,hgi]
      have hEndJ (j : I) (hj : j ∈ S) : ends g j = ends f j := by
        simp [ends,hgj j hj]
      have hFresh (j : I) (hj : j ∈ S) : Disjoint ({x,y} : Finset V) (ends f j) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        have hUsed : z ∈ F := mem_biUnion.mpr ⟨j,hj,hz'⟩
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hx hUsed
        · exact hy hUsed
      refine ⟨g,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rw [hgi]
          exact hxy
        · rw [hgj j hj]
          exact hR j hj
      · intro j hj k hk hne
        by_cases hjEq : j = i
        · have hkNe : k ≠ i := fun h => hne (hjEq.trans h.symm)
          have hkS : k ∈ S := (mem_insert.mp hk).resolve_left hkNe
          rw [hjEq,hEndI,hEndJ k hkS]
          exact hFresh k hkS
        · have hjS : j ∈ S := (mem_insert.mp hj).resolve_left hjEq
          by_cases hkEq : k = i
          · rw [hkEq,hEndJ j hjS,hEndI]
            exact (hFresh j hjS).symm
          · have hkS : k ∈ S := (mem_insert.mp hk).resolve_left hkEq
            rw [hEndJ j hjS,hEndJ k hkS]
            exact hD j hjS k hkS hne
  obtain ⟨f,hR,hD⟩ := hAll univ
  exact ⟨f,fun i => hR i (mem_univ _),
    fun i j h => hD i (mem_univ _) j (mem_univ _) h⟩

variable {C : Type v} [Fintype C] [DecidableEq C]

theorem select_requests [Nonempty V] (G : SimpleGraph V) (f : V → C)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) (a b : I → C)
    (hEdge : ∀ i, ∃ x y, G.Adj x y ∧ f x = a i ∧ f y = b i)
    (hSize : 4*(Fintype.card C)^2*Fintype.card I < Fintype.card V) :
    ∃ g : I → V × V,
      (∀ i, G.Adj (g i).1 (g i).2 ∧ f (g i).1 = a i ∧ f (g i).2 = b i) ∧
      ∀ i j, i ≠ j → Disjoint (ends g i) (ends g j) := by
  classical
  apply greedy (fun i x y => G.Adj x y ∧ f x = a i ∧ f y = b i)
  intro i F hF
  have hPay : 2*(Fintype.card C)^2*F.card < Fintype.card V := by
    calc
      _ ≤ (2*(Fintype.card C)^2)*(2*Fintype.card I) :=
        Nat.mul_le_mul_left _ hF
      _ = 4*(Fintype.card C)^2*Fintype.card I := by ring
      _ < _ := hSize
  obtain ⟨x,y,hxy,hxa,hyb,hx,hy⟩ :=
    cell_pair_avoiding G f hTr hInv (a i) (b i) (hEdge i) F hPay
  exact ⟨x,y,⟨hxy,hxa,hyb⟩,hx,hy⟩

/-- One request per ordered adjacent cell pair, restricted to a symmetric
external adjacency relation. Thus there are exactly two selected edges
per unordered adjacent cell pair, and no repeated terminal. -/
theorem select_all_ordered [Nonempty V] (G : SimpleGraph V) (f : V → C)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) (Q : C → C → Prop)
    (hEdge : ∀ a b, Q a b → ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b)
    (hSize : 4*(Fintype.card C)^4 < Fintype.card V) :
    ∃ g : {p : C × C // Q p.1 p.2} → V × V,
      (∀ i, G.Adj (g i).1 (g i).2 ∧ f (g i).1 = i.val.1 ∧
        f (g i).2 = i.val.2) ∧
      ∀ i j, i ≠ j → Disjoint (ends g i) (ends g j) := by
  classical
  let J := {p : C × C // Q p.1 p.2}
  letI : Fintype J := Fintype.ofFinite J
  have hCard : Fintype.card J ≤ (Fintype.card C)^2 := by
    have h := Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective
    simpa only [Fintype.card_prod,pow_two] using h
  have hPay : 4*(Fintype.card C)^2*Fintype.card J < Fintype.card V := by
    calc
      _ ≤ 4*(Fintype.card C)^2*(Fintype.card C)^2 := Nat.mul_le_mul_left _ hCard
      _ = 4*(Fintype.card C)^4 := by ring
      _ < _ := hSize
  exact select_requests G f hTr hInv (fun i : J => i.val.1) (fun i : J => i.val.2)
    (fun i => hEdge _ _ i.property) hPay

end DenseLovasz.ExternalEdges
