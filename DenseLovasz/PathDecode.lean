/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup

@[expose] public section

/-! Independent decoder for matching contractions. The proof has no
dependency on the robust-expansion or structural modules, allowing
an isolated Lean compilation. -/
namespace DenseLovasz.PathDecode

universe u v w
variable {A : Type u} {B : Type v} {V : Type w}

/-- Each contracted vertex x expands into the ordered pair
(right (M x), left x). -/
def expand (M : A ≃ B) (left : A → V) (right : B → V) : List A → List V
  | [] => []
  | x :: xs => right (M x) :: left x :: expand M left right xs

theorem mem_expand (M : A ≃ B) (left : A → V) (right : B → V)
    (l : List A) (v : V) :
    v ∈ expand M left right l ↔
      ∃ x ∈ l, v = right (M x) ∨ v = left x := by
  induction l with
  | nil => simp [expand]
  | cons x xs ih =>
    simp only [expand,List.mem_cons,ih]
    constructor
    · rintro (h|h|h)
      · exact ⟨x,Or.inl rfl,Or.inl h⟩
      · exact ⟨x,Or.inl rfl,Or.inr h⟩
      · obtain ⟨y,hy,he⟩ := h
        exact ⟨y,Or.inr hy,he⟩
    · rintro ⟨y,hy,he⟩
      rcases hy with rfl|hy
      · exact he.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr ⟨y,hy,he⟩)

/-- Distinct contracted vertices yield disjoint pairs of actual vertices. -/
theorem same_source (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b)
    {x y : A} {v : V}
    (hx : v = right (M x) ∨ v = left x)
    (hy : v = right (M y) ∨ v = left y) : x = y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact M.injective (hR (hx.symm.trans hy))
  · exact False.elim (hDis y (M x) (hy.symm.trans hx))
  · exact False.elim (hDis x (M y) (hx.symm.trans hy))
  · exact hL (hx.symm.trans hy)

theorem expand_nodup (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b) (l : List A) (hl : l.Nodup) :
    (expand M left right l).Nodup := by
  induction l with
  | nil => simp [expand]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hl
    have hnL : left x ∉ expand M left right xs := by
      intro h
      obtain ⟨y,hy,he⟩ := (mem_expand M left right xs (left x)).mp h
      have hxy := same_source M left right hL hR hDis (Or.inr rfl) he
      exact hx (hxy.symm ▸ hy)
    have hnR : right (M x) ∉ expand M left right xs := by
      intro h
      obtain ⟨y,hy,he⟩ := (mem_expand M left right xs (right (M x))).mp h
      have hxy := same_source M left right hL hR hDis (Or.inl rfl) he
      exact hx (hxy.symm ▸ hy)
    change (right (M x) :: left x :: expand M left right xs).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨hnL,ih hxs⟩⟩
    intro h
    rcases List.mem_cons.mp h with h|h
    · exact hDis x (M x) h.symm
    · exact hnR h

theorem expand_disjoint (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b) (l m : List A)
    (h : List.Disjoint l m) :
    List.Disjoint (expand M left right l) (expand M left right m) := by
  intro v hv hw
  obtain ⟨x,hx,he⟩ := (mem_expand M left right l v).mp hv
  obtain ⟨y,hy,hf⟩ := (mem_expand M left right m v).mp hw
  have hxy := same_source M left right hL hR hDis he hf
  exact h hx (hxy.symm ▸ hy)

theorem expand_head (M : A ≃ B) (left : A → V) (right : B → V)
    (x : A) (xs : List A) :
    (expand M left right (x :: xs)).head? = some (right (M x)) := rfl

theorem expand_last (M : A ≃ B) (left : A → V) (right : B → V)
    (l : List A) :
    (expand M left right l).getLast? = l.getLast?.map left := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change (right (M x) :: left x :: right (M y) :: left y ::
        expand M left right ys).getLast? = (x :: y :: ys).getLast?.map left
      simpa only [List.getLast?_cons_cons,expand] using ih

/-- A chain of contracted arcs expands to a physical graph chain.
The matching edges are traversed right-to-left, then the arc from
x to y contributes the physical edge left x -- right (M y). -/
theorem expand_chain (G : SimpleGraph V) (r : A → B → Prop)
    (M : A ≃ B) (left : A → V) (right : B → V)
    (hEdge : ∀ a b, r a b → G.Adj (left a) (right b))
    (hM : ∀ a, r a (M a)) (l : List A)
    (hl : l.IsChain (fun x y => r x (M y) ∧ x ≠ y)) :
    (expand M left right l).IsChain G.Adj := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact List.IsChain.cons_cons (hEdge x (M x) (hM x)).symm (.singleton _)
    | cons y ys =>
      have ht := ih hl.tail
      have hxy := hEdge x (M y) hl.rel.1
      change (right (M y) :: left y :: expand M left right ys).IsChain G.Adj at ht
      exact List.IsChain.cons_cons (hEdge x (M x) (hM x)).symm
        (List.IsChain.cons_cons hxy ht)

/-- A disjoint spanning family of contracted paths lifts to a disjoint
spanning family in the physical graph. The paths run from right b_i
to left a_i. The user of the theorem may reverse them. -/
theorem decode_family (G : SimpleGraph V) (r : A → B → Prop)
    (M : A ≃ B) (left : A → V) (right : B → V)
    (hL : Function.Injective left) (hR : Function.Injective right)
    (hDis : ∀ a b, left a ≠ right b)
    (hCover : ∀ v, (∃ a, left a = v) ∨ (∃ b, right b = v))
    (hEdge : ∀ a b, r a b → G.Adj (left a) (right b))
    (hM : ∀ a, r a (M a))
    {I : Type*} (a : I → A) (b : I → B) (tail : I → List A)
    (hChain : ∀ i, (M.symm (b i) :: tail i).IsChain (fun x y => r x (M y) ∧ x ≠ y))
    (hLast : ∀ i, (M.symm (b i) :: tail i).getLast? = some (a i))
    (hND : ∀ i, (M.symm (b i) :: tail i).Nodup)
    (hSep : ∀ i j, i ≠ j → List.Disjoint (M.symm (b i) :: tail i) (M.symm (b j) :: tail j))
    (hAll : ∀ x, ∃ i, x ∈ M.symm (b i) :: tail i) :
    ∃ P : I → List V,
      (∀ i, (P i).head? = some (right (b i)) ∧ (P i).getLast? = some (left (a i)) ∧
        (P i).Nodup ∧ (P i).IsChain G.Adj) ∧
      (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
      ∀ v, ∃ i, v ∈ P i := by
  let P := fun i => expand M left right (M.symm (b i) :: tail i)
  refine ⟨P,?_,?_,?_⟩
  · intro i
    refine ⟨?_,?_,expand_nodup M left right hL hR hDis _ (hND i),
      expand_chain G r M left right hEdge hM _ (hChain i)⟩
    · change (expand M left right (M.symm (b i) :: tail i)).head? = _
      rw [expand_head,M.apply_symm_apply]
    · change (expand M left right (M.symm (b i) :: tail i)).getLast? = _
      rw [expand_last,hLast i]
      rfl
  · intro i j hij
    exact expand_disjoint M left right hL hR hDis _ _ (hSep i j hij)
  · intro v
    rcases hCover v with ⟨x,hx⟩|⟨y,hy⟩
    · obtain ⟨i,hi⟩ := hAll x
      exact ⟨i,(mem_expand M left right _ v).mpr ⟨x,hi,Or.inr hx.symm⟩⟩
    · obtain ⟨i,hi⟩ := hAll (M.symm y)
      refine ⟨i,(mem_expand M left right _ v).mpr ⟨M.symm y,hi,Or.inl ?_⟩⟩
      rw [M.apply_symm_apply]
      exact hy.symm

end DenseLovasz.PathDecode
