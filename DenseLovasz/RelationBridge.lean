/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.BipartiteExpansion
public import DenseLovasz.MatchingContraction

@[expose] public section

/-! Convert physical bipartite cuts into the relation on their two
subtype carriers. This adapter changes no normalization. -/
namespace DenseLovasz.RelationBridge
open Finset
open DenseLovasz.Islands DenseLovasz.IronCut DenseLovasz.Incidence
open DenseLovasz.BipartiteExpansion DenseLovasz.MatchingContraction
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def valEmb (A : Finset V) : A ↪ V :=
  ⟨Subtype.val,Subtype.val_injective⟩

def rel (H : SimpleGraph V) (A B : Finset V) (a : A) (b : B) : Prop :=
  H.Adj a.val b.val

theorem map_subset (A : Finset V) (S : Finset A) :
    S.map (valEmb A) ⊆ A := by
  intro v hv
  obtain ⟨a,ha,he⟩ := mem_map.mp hv
  have h : a.val = v := he
  exact h ▸ a.property

theorem univ_map (A : Finset V) :
    (univ : Finset A).map (valEmb A) = A := by
  ext v
  constructor
  · exact fun h => map_subset A univ h
  · intro hv
    exact mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩

theorem filter_map_count (A : Finset V) (S : Finset A) (p : V → Prop) :
    (S.filter fun a => p a.val).card =
      ((S.map (valEmb A)).filter p).card := by
  classical
  apply card_bij (fun a _ => a.val)
  · intro a ha
    have hh := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_map.mpr ⟨a,hh.1,rfl⟩,hh.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro v hv
    have hh := mem_filter.mp hv
    obtain ⟨a,ha,he⟩ := mem_map.mp hh.1
    have he' : a.val = v := he
    exact ⟨a,mem_filter.mpr ⟨ha,he'.symm ▸ hh.2⟩,he'⟩

theorem count_to (H : SimpleGraph V) (A B : Finset V) (S : Finset A) (b : B) :
    (countTo (rel H A B) S b : ℝ) = localCount H (S.map (valEmb A)) b.val := by
  classical
  have h := filter_map_count A S (H.Adj b.val)
  have he : (S.filter fun a => rel H A B a b) =
      S.filter (fun a => H.Adj b.val a.val) := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      have hh := mem_filter.mp ha
      exact mem_filter.mpr ⟨hh.1, (H.adj_comm a.val b.val).mp hh.2⟩
    · intro ha
      have hh := mem_filter.mp ha
      exact mem_filter.mpr ⟨hh.1, (H.adj_comm a.val b.val).mpr hh.2⟩
  unfold countTo localCount
  rw [he,h]

theorem count_from (H : SimpleGraph V) (A B : Finset V) (T : Finset B) (a : A) :
    (countFrom (rel H A B) T a : ℝ) = localCount H (T.map (valEmb B)) a.val := by
  classical
  unfold countFrom localCount rel
  exact_mod_cast filter_map_count B T (H.Adj a.val)

/-- The robust neighbor finsets agree exactly after forgetting subtypes. -/
theorem rn_map (H : SimpleGraph V) (A B : Finset V) (hEq : A.card = B.card)
    (nu : ℝ) (S : Finset A) :
    (rn (rel H A B) nu S).map (valEmb B) = bipRN H B (S.map (valEmb A)) nu := by
  classical
  have hCard : (Fintype.card A : ℝ) = (B.card : ℝ) := by
    rw [Fintype.card_coe,hEq]
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,he⟩ := mem_map.mp hv
    have h' : b.val = v := he
    have hc := (mem_filter.mp hb).2
    rw [count_to H A B S b,hCard,h'] at hc
    exact mem_filter.mpr ⟨h' ▸ b.property,hc⟩
  · intro hv
    have hh := mem_filter.mp hv
    let b : B := ⟨v,hh.1⟩
    refine mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [count_to H A B S b,hCard]
    exact hh.2

theorem relation_robust (H : SimpleGraph V) (A B : Finset V) (hEq : A.card = B.card)
    (nu tau : ℝ) (h : BipRobust H A B nu tau) :
    RelRobust (rel H A B) nu tau := by
  classical
  intro S hlo hhi
  have hlo' : tau*(A.card : ℝ) ≤ ((S.map (valEmb A)).card : ℝ) := by
    simpa only [card_map,Fintype.card_coe] using hlo
  have hhi' : ((S.map (valEmb A)).card : ℝ) ≤ (1-tau)*(A.card : ℝ) := by
    simpa only [card_map,Fintype.card_coe] using hhi
  have hg := h (S.map (valEmb A)) (map_subset A S) hlo' hhi'
  rw [← rn_map H A B hEq nu S,card_map,card_map] at hg
  simpa only [Fintype.card_coe] using hg

/-- When every neighbor lies in T, the restricted degree is the
whole physical degree. -/
theorem localCount_full (H : SimpleGraph V) (T : Finset V) (x : V)
    (h : ∀ y, H.Adj x y → y ∈ T) :
    localCount H T x = (vertexDegree H x : ℝ) := by
  classical
  have he : T.filter (H.Adj x) = univ.filter (H.Adj x) := by
    ext y
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hh => hh.2,fun hh => ⟨h y hh,hh⟩⟩
  simp only [localCount,vertexDegree,he]

theorem degree_from (H : SimpleGraph V) (A B : Finset V)
    (h : ∀ a ∈ A, ∀ v, H.Adj a v → v ∈ B) (a : A) :
    (countFrom (rel H A B) univ a : ℝ) = (vertexDegree H a.val : ℝ) := by
  rw [count_from,univ_map]
  exact localCount_full H B a.val (h a.val a.property)

theorem degree_to (H : SimpleGraph V) (A B : Finset V)
    (h : ∀ b ∈ B, ∀ v, H.Adj b v → v ∈ A) (b : B) :
    (countTo (rel H A B) univ b : ℝ) = (vertexDegree H b.val : ℝ) := by
  rw [count_to,univ_map]
  exact localCount_full H A b.val (h b.val b.property)

/-- A genuine Boolean bipartition satisfies the neighbor restriction
needed by the preceding degree lemmas. -/
theorem neighbors_opposite (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool) {x y : V}
    (hx : x ∈ side c i) (hy : H.Adj x y) :
    y ∈ side c (!i) := by
  have hx' := (mem_filter.mp hx).2
  have hn := hB x y hy
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  cases i <;> cases h : c y <;> simp_all

theorem sides_cover (c : V → Bool) (i : Bool) :
    side c i ∪ side c (!i) = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  apply mem_union.mpr
  by_cases hx : c x = i
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hx⟩)
  · right
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    cases i <;> cases hc : c x <;> simp_all

end DenseLovasz.RelationBridge
