/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.CircuitFusion

@[expose] public section

/-! Initial local pairings and the quotient connectivity premise of
CircuitFusion. -/
namespace DenseLovasz.PairingInput
open Finset CircuitFusion SimpleGraph
open scoped Classical
universe u v
variable {T : Type u} {B : Type v}
variable [Fintype T] [DecidableEq T]

abbrev Fiber (block : T → B) (color : T → Bool) (b : B) (c : Bool) :=
  {t : T // block t = b ∧ color t = c}

noncomputable instance fiberFintype (block : T → B) (color : T → Bool)
    (b : B) (c : Bool) : Fintype (Fiber block color b c) :=
  Fintype.ofFinite _

/-- The only input needed for the initial local matching is equality
of the numbers of terminals of the two colors in each block. -/
theorem pairing_of_balance (block : T → B) (color : T → Bool)
    (hBalance : ∀ b, Fintype.card (Fiber block color b false) =
      Fintype.card (Fiber block color b true)) :
    ∃ p : T → T, Valid block color p := by
  classical
  let M : ∀ b : B, Fiber block color b false ≃ Fiber block color b true :=
    fun b => Fintype.equivOfCardEq (hBalance b)
  let p : T → T := fun t =>
    if h : color t = false then
      (M (block t) ⟨t,rfl,h⟩).val
    else
      ((M (block t)).symm ⟨t,rfl,by
        cases hc : color t
        · exact False.elim (h hc)
        · rfl⟩).val
  have h0 (b : B) (x : Fiber block color b false) :
      p x.val = (M b x).val := by
    rcases x with ⟨x,hx,hc⟩
    subst b
    simp [p,hc]
  have h1 (b : B) (x : Fiber block color b true) :
      p x.val = ((M b).symm x).val := by
    rcases x with ⟨x,hx,hc⟩
    subst b
    simp [p,hc]
  refine ⟨p,⟨?_,?_,?_⟩⟩
  · intro t
    cases hc : color t
    · let x : Fiber block color (block t) false := ⟨t,rfl,hc⟩
      change p (p x.val) = x.val
      rw [h0 (block t) x,h1 (block t) (M (block t) x),Equiv.symm_apply_apply]
    · let x : Fiber block color (block t) true := ⟨t,rfl,hc⟩
      change p (p x.val) = x.val
      rw [h1 (block t) x,h0 (block t) ((M (block t)).symm x),Equiv.apply_symm_apply]
  · intro t
    cases hc : color t
    · let x : Fiber block color (block t) false := ⟨t,rfl,hc⟩
      change block (p x.val) = block t
      rw [h0 (block t) x]
      exact (M (block t) x).property.1
    · let x : Fiber block color (block t) true := ⟨t,rfl,hc⟩
      change block (p x.val) = block t
      rw [h1 (block t) x]
      exact ((M (block t)).symm x).property.1
  · intro t
    cases hc : color t
    · let x : Fiber block color (block t) false := ⟨t,rfl,hc⟩
      change color (p x.val) ≠ false
      rw [h0 (block t) x,(M (block t) x).property.2]
      decide
    · let x : Fiber block color (block t) true := ⟨t,rfl,hc⟩
      change color (p x.val) ≠ true
      rw [h1 (block t) x,((M (block t)).symm x).property.2]
      decide

/-- Connectedness of a quotient graph with every quotient adjacency
represented by an external terminal edge supplies the required
block-saturated cut condition. -/
theorem quotient_cut (Q : SimpleGraph B) (hConn : Q.Preconnected)
    (block : T → B) (e : T → T)
    (hEdge : ∀ b c, Q.Adj b c → ∃ t : T, block t = b ∧ block (e t) = c)
    (S : Finset T) (hE : Closed e S)
    (hWhole : ∀ x ∈ S, ∀ y, block x = block y → y ∈ S) :
    S = ∅ ∨ S = univ := by
  classical
  by_cases hEmpty : S = ∅
  · exact Or.inl hEmpty
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
  let P : B → Prop := fun b => ∀ t : T, block t = b → t ∈ S
  have hRoot : P (block x) := by
    intro t ht
    exact hWhole x hx t ht.symm
  have hStep : ∀ b c, P b → Q.Adj b c → P c := by
    intro b c hb hbc t ht
    obtain ⟨z,hzb,hzc⟩ := hEdge b c hbc
    have hz := hb z hzb
    exact hWhole (e z) (hE z hz) t (hzc.trans ht.symm)
  have hPropagate : ∀ {b c}, Q.Walk b c → P b → P c := by
    intro b c w
    induction w with
    | nil => exact fun h => h
    | cons h w ih =>
      intro hb
      exact ih (hStep _ _ hb h)
  right
  apply eq_univ_of_forall
  intro t
  obtain ⟨w⟩ := hConn (block x) (block t)
  exact hPropagate w hRoot t rfl

/-- The two purely finite inputs to the circuit fusion theorem suffice:
local terminal balance and a connected external quotient. -/
theorem pairing_of_connected_quotient (Q : SimpleGraph B) (hConn : Q.Preconnected)
    (block : T → B) (color : T → Bool) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hEdge : ∀ b c, Q.Adj b c → ∃ t : T, block t = b ∧ block (e t) = c)
    (hBalance : ∀ b, Fintype.card (Fiber block color b false) =
      Fintype.card (Fiber block color b true)) :
    ∃ p : T → T, Valid block color p ∧
      ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ := by
  obtain ⟨p0,hp0⟩ := pairing_of_balance block color hBalance
  exact exists_connected_pairing block color e he heNo
    (fun S hE hWhole => quotient_cut Q hConn block e hEdge S hE hWhole) p0 hp0

end DenseLovasz.PairingInput
