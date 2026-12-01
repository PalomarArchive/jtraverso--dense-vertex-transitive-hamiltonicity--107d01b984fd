/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.ExternalEdges

@[expose] public section

/-! Actual external terminals indexed by ordered cell edges and an
endpoint bit. Independent of the structural and local routing chains. -/
namespace DenseLovasz.Terminals

open Finset SimpleGraph
open scoped Classical
universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

abbrev Arc (Q : SimpleGraph C) := {i : C × C // Q.Adj i.1 i.2}
abbrev Terminal (Q : SimpleGraph C) := Arc Q × Bool

noncomputable instance arcFintype (Q : SimpleGraph C) : Fintype (Arc Q) :=
  Fintype.ofFinite _

def mate (Q : SimpleGraph C) (t : Terminal Q) : Terminal Q :=
  (t.1, !t.2)

theorem mate_invol (Q : SimpleGraph C) : Function.Involutive (mate Q) := by
  intro t
  rcases t with ⟨i,b⟩
  cases b <;> rfl

theorem mate_ne (Q : SimpleGraph C) (t : Terminal Q) : mate Q t ≠ t := by
  intro h
  have h' := congrArg Prod.snd h
  cases hb : t.2 <;> simp [mate,hb] at h'

def cell (Q : SimpleGraph C) (t : Terminal Q) : C :=
  if t.2 then t.1.val.2 else t.1.val.1

def endpoint (Q : SimpleGraph C) (g : Arc Q → V × V) (t : Terminal Q) : V :=
  if t.2 then (g t.1).2 else (g t.1).1

theorem endpoint_mem (Q : SimpleGraph C) (g : Arc Q → V × V) (t : Terminal Q) :
    endpoint Q g t ∈ ExternalEdges.ends g t.1 := by
  classical
  rcases t with ⟨i,b⟩
  cases b <;> simp [endpoint,ExternalEdges.ends]

/-- Distinct physical selected edges and absence of loops give an
injective embedding of the terminal carrier. -/
theorem endpoint_injective (G : SimpleGraph V) (Q : SimpleGraph C)
    (g : Arc Q → V × V)
    (hG : ∀ i, G.Adj (g i).1 (g i).2)
    (hDis : ∀ i j, i ≠ j → Disjoint (ExternalEdges.ends g i) (ExternalEdges.ends g j)) :
    Function.Injective (endpoint Q g) := by
  intro x y hxy
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  have hij : i = j := by
    by_contra hn
    have hx := endpoint_mem Q g (i,b)
    have hy := endpoint_mem Q g (j,c)
    rw [← hxy] at hy
    exact Finset.disjoint_left.mp (hDis i j hn) hx hy
  subst j
  cases b <;> cases c
  · rfl
  · exact False.elim ((hG i).ne (by simpa [endpoint] using hxy))
  · exact False.elim ((hG i).ne' (by simpa [endpoint] using hxy))
  · rfl

theorem endpoint_edge (G : SimpleGraph V) (Q : SimpleGraph C)
    (g : Arc Q → V × V) (hG : ∀ i, G.Adj (g i).1 (g i).2)
    (t : Terminal Q) :
    G.Adj (endpoint Q g t) (endpoint Q g (mate Q t)) := by
  rcases t with ⟨i,b⟩
  cases b
  · exact hG i
  · exact (hG i).symm

theorem endpoint_cell (Q : SimpleGraph C) (f : V → C)
    (g : Arc Q → V × V)
    (hF : ∀ i, f (g i).1 = i.val.1 ∧ f (g i).2 = i.val.2)
    (t : Terminal Q) :
    f (endpoint Q g t) = cell Q t := by
  rcases t with ⟨i,b⟩
  cases b
  · exact (hF i).1
  · exact (hF i).2

theorem cell_edge (Q : SimpleGraph C) (t : Terminal Q) :
    Q.Adj (cell Q t) (cell Q (mate Q t)) := by
  rcases t with ⟨i,b⟩
  cases b
  · exact i.property
  · exact i.property.symm

/-- The ordered-edge reversal, together with reversal of the endpoint
bit, keeps the cell of a terminal unchanged. -/
def reverseArc (Q : SimpleGraph C) (i : Arc Q) : Arc Q :=
  ⟨(i.val.2,i.val.1),i.property.symm⟩

def reverseTerminal (Q : SimpleGraph C) (t : Terminal Q) : Terminal Q :=
  (reverseArc Q t.1, !t.2)

theorem reverse_invol (Q : SimpleGraph C) :
    Function.Involutive (reverseTerminal Q) := by
  rintro ⟨⟨⟨a,b⟩,hab⟩,i⟩
  cases i <;> rfl

theorem reverse_cell (Q : SimpleGraph C) (t : Terminal Q) :
    cell Q (reverseTerminal Q t) = cell Q t := by
  rcases t with ⟨i,b⟩
  cases b <;> rfl

abbrev AtColor (Q : SimpleGraph C) (parent : C → B) (color : Terminal Q → Bool)
    (b : B) (i : Bool) :=
  {t : Terminal Q // parent (cell Q t) = b ∧ color t = i}

/-- For a robust block, use the endpoint bit as an artificial color.
Reversal preserves the cell and exchanges the colors, so every
block has equal numbers of both kinds of terminal. -/
def robustBalanceEquiv (Q : SimpleGraph C) (parent : C → B) (b : B) :
    AtColor Q parent Prod.snd b false ≃ AtColor Q parent Prod.snd b true where
  toFun x := ⟨reverseTerminal Q x.val,by rw [reverse_cell]; exact x.property.1,
    by
       change (!x.val.2) = true
       have hx : x.val.2 = false := x.property.2
       rw [hx]
       rfl⟩
  invFun x := ⟨reverseTerminal Q x.val,by rw [reverse_cell]; exact x.property.1,
    by
       change (!x.val.2) = false
       have hx : x.val.2 = true := x.property.2
       rw [hx]
       rfl⟩
  left_inv x := Subtype.ext (reverse_invol Q x.val)
  right_inv x := Subtype.ext (reverse_invol Q x.val)

noncomputable def neighborTerminalEquiv (Q : SimpleGraph C) (a : C) :
    {t : Terminal Q // cell Q t = a} ≃ Q.neighborSet a × Bool where
  toFun t := by
    rcases t with ⟨⟨i,b⟩,ht⟩
    cases b
    · exact (⟨i.val.2, by
        change i.val.1 = a at ht
        rw [← ht]
        exact i.property⟩, false)
    · exact (⟨i.val.1, by
        change i.val.2 = a at ht
        rw [← ht]
        exact i.property.symm⟩, true)
  invFun x := by
    rcases x with ⟨z,b⟩
    cases b
    · exact ⟨(⟨(a,z.val),z.property⟩,false),rfl⟩
    · exact ⟨(⟨(z.val,a),z.property.symm⟩,true),rfl⟩
  left_inv := by
    rintro ⟨⟨⟨⟨c,d⟩,hcd⟩,i⟩,hi⟩
    cases i
    · change c = a at hi
      subst c
      rfl
    · change d = a at hi
      subst d
      rfl
  right_inv := by
    rintro ⟨z,i⟩
    cases i <;> rfl

/-- Exactly twice the degree of a cell in the external cell graph. -/
theorem card_terminals_at_cell (Q : SimpleGraph C) [DecidableRel Q.Adj] (a : C) :
    Fintype.card {t : Terminal Q // cell Q t = a} = 2*Q.degree a := by
  classical
  rw [Fintype.card_congr (neighborTerminalEquiv Q a), Fintype.card_prod,
    SimpleGraph.card_neighborSet_eq_degree]
  simp [Nat.mul_comm]

/-- In the bipartite branch, every pair (block,half) identifies
exactly one cell. Thus terminal color fibers are exactly cell fibers. -/
def halfFiberEquiv (Q : SimpleGraph C) (parent : C → B) (half : C → Bool)
    (a : B × Bool → C)
    (hA : ∀ b i, parent (a (b,i)) = b ∧ half (a (b,i)) = i)
    (hInv : ∀ c, a (parent c,half c) = c)
    (b : B) (i : Bool) :
    AtColor Q parent (fun t => half (cell Q t)) b i ≃
      {t : Terminal Q // cell Q t = a (b,i)} where
  toFun t := ⟨t.val,by
    have hh := hInv (cell Q t.val)
    have hb : parent (cell Q t.val) = b := t.property.1
    have hi : half (cell Q t.val) = i := t.property.2
    rw [hb,hi] at hh
    exact hh.symm⟩
  invFun t := ⟨t.val,by
    change parent (cell Q t.val) = b ∧ half (cell Q t.val) = i
    rw [t.property]
    exact hA b i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bipartite_balance (Q : SimpleGraph C) [DecidableRel Q.Adj]
    (parent : C → B) (half : C → Bool)
    (a : B × Bool → C)
    (hA : ∀ b i, parent (a (b,i)) = b ∧ half (a (b,i)) = i)
    (hInv : ∀ c, a (parent c,half c) = c)
    (hReg : ∀ c d, Q.degree c = Q.degree d)
    (b : B) :
    Fintype.card (AtColor Q parent (fun t => half (cell Q t)) b false) =
      Fintype.card (AtColor Q parent (fun t => half (cell Q t)) b true) := by
  classical
  rw [Fintype.card_congr (halfFiberEquiv Q parent half a hA hInv b false),
    Fintype.card_congr (halfFiberEquiv Q parent half a hA hInv b true),
    card_terminals_at_cell Q,card_terminals_at_cell Q,hReg (a (b,false)) (a (b,true))]

theorem card_terminal_bound (Q : SimpleGraph C) :
    Fintype.card (Terminal Q) ≤ 2*(Fintype.card C)^2 := by
  have h := Fintype.card_le_of_injective (fun i : Arc Q => i.val) Subtype.val_injective
  rw [Fintype.card_prod] at h
  rw [Fintype.card_prod,Fintype.card_bool,pow_two]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 h

/-- The quotient by original block labels: internal edges disappear. -/
def blockGraph (G : SimpleGraph V) (f : V → B) : SimpleGraph B where
  Adj a b := a ≠ b ∧ ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b
  symm.symm a b h := by
    obtain ⟨hn,x,y,hxy,hxa,hyb⟩ := h
    exact ⟨hn.symm,y,x,hxy.symm,hyb,hxa⟩
  loopless.irrefl a h := h.1 rfl

theorem quotient_preconnected (G : SimpleGraph V) (f : V → B)
    (hf : Function.Surjective f) (hG : G.Preconnected) :
    (blockGraph G f).Preconnected := by
  intro a b
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  obtain ⟨P⟩ := hG x y
  induction P with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | @cons x z y hx P ih =>
    have hStep : (blockGraph G f).Reachable (f x) (f z) := by
      by_cases h : f x = f z
      · rw [h]
      · have he : (blockGraph G f).Adj (f x) (f z) := ⟨h,x,z,hx,rfl,rfl⟩
        exact he.reachable
    exact hStep.trans ih

/-- Every external block adjacency is represented by a selected
ordered cell-pair terminal, when Q includes every host external edge. -/
theorem quotient_covered (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (Q : SimpleGraph C)
    (hQ : ∀ x y, G.Adj x y → parent (f x) ≠ parent (f y) → Q.Adj (f x) (f y))
    (b c : B) (hbc : (blockGraph G (parent ∘ f)).Adj b c) :
    ∃ t : Terminal Q, parent (cell Q t) = b ∧
      parent (cell Q (mate Q t)) = c := by
  obtain ⟨hne,x,y,hxy,hxb,hyc⟩ := hbc
  have hne' : parent (f x) ≠ parent (f y) := by
    change parent (f x) = b at hxb
    change parent (f y) = c at hyc
    rw [hxb,hyc]
    exact hne
  exact ⟨(⟨(f x,f y),hQ x y hxy hne'⟩,false),hxb,hyc⟩

end DenseLovasz.Terminals
