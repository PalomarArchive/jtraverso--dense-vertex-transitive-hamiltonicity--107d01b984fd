/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.PhysicalSplice
public import DenseLovasz.PairingInput

@[expose] public section

/-! Glue all blockwise spanning path families into the physical splice.
Index each local pair by its color-false terminal. This avoids choosing
a second pairing or enumerating a global alternating circuit. -/
namespace DenseLovasz.BlockRouting
open Finset SimpleGraph
open DenseLovasz.CircuitFusion DenseLovasz.PairingInput
open scoped Classical
universe u v w
variable {V : Type u} {T : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

/-- For a single block, the paths exhaust exactly that block and
connect precisely its prescribed terminal pairs. -/
def LocalRoutes (G : SimpleGraph V) (blockOf : V → B)
    (emb : T → V) (block : T → B) (color : T → Bool)
    (p : T → T) (b : B) : Prop :=
  ∃ P : ∀ i : Fiber block color b false, G.Walk (emb i.val) (emb (p i.val)),
    (∀ i, (P i).IsPath) ∧
    (∀ i v, v ∈ (P i).support → blockOf v = b) ∧
    (∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support) ∧
    (∀ v, blockOf v = b → ∃ i, v ∈ (P i).support)

theorem local_index_nonempty (block : T → B) (color : T → Bool)
    (p : T → T) (hp : Valid block color p)
    (b : B) (hHas : ∃ t, block t = b) :
    Nonempty (Fiber block color b false) := by
  obtain ⟨t,ht⟩ := hHas
  cases hc : color t
  · exact ⟨⟨t,ht,hc⟩⟩
  · have hFlip := hp.flip t
    have hFalse : color (p t) = false := by
      cases h : color (p t) <;> simp_all
    exact ⟨⟨p t,(hp.within t).trans ht,hFalse⟩⟩

theorem local_index_card (block : T → B) (color : T → Bool) (b : B) :
    Fintype.card (Fiber block color b false) ≤ Fintype.card T :=
  Fintype.card_le_of_injective (fun i : Fiber block color b false => i.val)
    Subtype.val_injective

/-- The physical paths from all blocks give a global Hamiltonian
cycle. All geometric requirements on the splice follow from local
support containment and the matched terminal system. -/
theorem assemble (G : SimpleGraph V) [Nonempty T]
    (blockOf : V → B) (emb : T → V) (block : T → B) (color : T → Bool)
    (e p : T → T)
    (he : Function.Involutive e) (heNo : ∀ t, e t ≠ t)
    (hp : Valid block color p)
    (hEmb : Function.Injective emb)
    (hLabel : ∀ t, blockOf (emb t) = block t)
    (hDifferent : ∀ t, block t ≠ block (e t))
    (hExt : ∀ t, G.Adj (emb t) (emb (e t)))
    (hCuts : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ)
    (hLocal : ∀ b, LocalRoutes G blockOf emb block color p b) :
    G.IsHamiltonian := by
  classical
  unfold LocalRoutes at hLocal
  choose R hR using hLocal
  let I := Σ b : B, Fiber block color b false
  let a : I → T := fun i => i.2.val
  let z : I → T := fun i => p (a i)
  let P : ∀ i : I, G.Walk (emb (a i)) (emb (z i)) :=
    fun i => R i.1 i.2
  have hPath : ∀ i : I, (P i).IsPath := fun i => (hR i.1).1 i.2
  have hSupport : ∀ (i : I) (v : V), v ∈ (P i).support → blockOf v = i.1 :=
    fun i v hv => (hR i.1).2.1 i.2 v hv
  have hEnds : ∀ t, ∃ i : I, t = a i ∨ t = z i := by
    intro t
    cases hc : color t
    · exact ⟨⟨block t,⟨t,rfl,hc⟩⟩,Or.inl rfl⟩
    · have hf := hp.flip t
      have hFalse : color (p t) = false := by
        cases h : color (p t) <;> simp_all
      refine ⟨⟨block (p t),⟨p t,rfl,hFalse⟩⟩,Or.inr ?_⟩
      exact (hp.invol t).symm
  have hLen : ∀ i : I, 0 < (P i).length := by
    intro i
    by_contra! h
    have hZero : (P i).length = 0 := by omega
    have hStart := (P i).getVert_zero
    have hEnd := (P i).getVert_length
    rw [hZero] at hEnd
    exact hp.nofix (a i) (hEmb (hEnd.symm.trans hStart))
  have hSep : ∀ i j : I, i ≠ j → List.Disjoint (P i).support (P j).support := by
    rintro ⟨b,i⟩ ⟨c,j⟩ hne
    by_cases hbc : b = c
    · subst c
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact (hR b).2.2.1 i j hij
    · intro v hv hw
      exact hbc ((hSupport ⟨b,i⟩ v hv).symm.trans (hSupport ⟨c,j⟩ v hw))
  have hAll : ∀ v : V, ∃ i : I, v ∈ (P i).support := by
    intro v
    obtain ⟨i,hi⟩ := (hR (blockOf v)).2.2.2 v rfl
    exact ⟨⟨blockOf v,i⟩,hi⟩
  have hOutside : ∀ t (i : I), emb t ∈ (P i).support →
      emb (e t) ∉ (P i).support := by
    intro t i ht ht'
    have h1 := hSupport i (emb t) ht
    have h2 := hSupport i (emb (e t)) ht'
    rw [hLabel t] at h1
    rw [hLabel (e t)] at h2
    exact hDifferent t (h1.trans h2.symm)
  exact PhysicalSplice.hamiltonian_splice G emb e p he hp.invol heNo hEmb
    a z P (fun _ => rfl) hEnds hPath hLen hSep hAll hExt hOutside hCuts

end DenseLovasz.BlockRouting
