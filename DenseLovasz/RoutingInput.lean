/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.Terminals
public import DenseLovasz.PairingInput

@[expose] public section

/-! Construct the genuine external cell graph and the global matched
terminal system. Its assumptions are coherent finite labels, not
Hamiltonicity or the existence of external matching edges. -/
namespace DenseLovasz.RoutingInput

open Finset SimpleGraph
open DenseLovasz.CellOrbits DenseLovasz.Terminals
open scoped Classical
universe u v w
variable {V : Type u} {C : Type v} {B : Type w}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def CoherentAction (G : SimpleGraph V) (f : V → C) (parent : C → B) : Prop :=
  ∀ e : Equiv.Perm V, Aut G e →
    ∃ s : Equiv.Perm C, Lift G f e s ∧
      ∀ a b, parent (s a) = parent (s b) ↔ parent a = parent b

/-- External adjacency of cells: exclude all edges within an
original block, even when that block has two cells. -/
def externalGraph (G : SimpleGraph V) (f : V → C) (parent : C → B) :
    SimpleGraph C where
  Adj a b := parent a ≠ parent b ∧
    ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b
  symm.symm a b h := by
    obtain ⟨hn,x,y,hxy,hx,hy⟩ := h
    exact ⟨hn.symm,y,x,hxy.symm,hy,hx⟩
  loopless.irrefl a h := h.1 rfl

theorem fine_invariant (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (h : CoherentAction G f parent) : InvariantLabel G f := by
  intro e he
  obtain ⟨s,hs,_⟩ := h e he
  exact ⟨s,hs⟩

theorem external_aut (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s)
    (hs : ∀ a b, parent (s a) = parent (s b) ↔ parent a = parent b) :
    Aut (externalGraph G f parent) s := by
  intro a b
  constructor
  · rintro ⟨hn,x,y,hxy,hx,hy⟩
    have hne : parent a ≠ parent b := fun h => hn ((hs a b).mpr h)
    refine ⟨hne,e.symm x,e.symm y,?_,?_,?_⟩
    · apply (he.1 (e.symm x) (e.symm y)).mp
      simpa only [Equiv.apply_symm_apply] using hxy
    · apply s.injective
      rw [← he.2 (e.symm x),Equiv.apply_symm_apply,hx]
    · apply s.injective
      rw [← he.2 (e.symm y),Equiv.apply_symm_apply,hy]
  · rintro ⟨hn,x,y,hxy,hx,hy⟩
    refine ⟨fun h => hn ((hs a b).mp h),e x,e y,(he.1 x y).mpr hxy,?_,?_⟩
    · rw [he.2 x,hx]
    · rw [he.2 y,hy]

theorem external_transitive (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (hf : Function.Surjective f)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent) :
    ∀ a b : C, ∃ s : Equiv.Perm C, Aut (externalGraph G f parent) s ∧ s a = b := by
  intro a b
  obtain ⟨x,hx⟩ := hf a
  obtain ⟨y,hy⟩ := hf b
  obtain ⟨e,he,hxy⟩ := hTr x y
  obtain ⟨s,hs,hPar⟩ := hInv e he
  refine ⟨s,external_aut G f parent e s hs hPar,?_⟩
  have h := hs.2 x
  rw [hxy,hx,hy] at h
  exact h.symm

theorem degree_eq_under_aut (Q : SimpleGraph C) [DecidableRel Q.Adj]
    (s : Equiv.Perm C) (hs : Aut Q s) (a : C) :
    Q.degree (s a) = Q.degree a := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply card_bij (fun x _ => s x)
  · intro x hx
    have hh : Q.Adj a x := by simpa only [SimpleGraph.mem_neighborFinset] using hx
    have he := (hs a x).mpr hh
    simpa only [SimpleGraph.mem_neighborFinset] using he
  · intro x _ y _ h
    exact s.injective h
  · intro y hy
    have hh : Q.Adj (s a) y := by simpa only [SimpleGraph.mem_neighborFinset] using hy
    refine ⟨s.symm y,?_,s.apply_symm_apply y⟩
    have he : Q.Adj a (s.symm y) :=
      (hs a (s.symm y)).mp (by simpa only [Equiv.apply_symm_apply] using hh)
    simpa only [SimpleGraph.mem_neighborFinset] using he

theorem external_regular (G : SimpleGraph V) (f : V → C) (parent : C → B)
    [DecidableRel (externalGraph G f parent).Adj]
    (hf : Function.Surjective f)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent) :
    ∀ a b, (externalGraph G f parent).degree a = (externalGraph G f parent).degree b := by
  intro a b
  obtain ⟨s,hs,hab⟩ := external_transitive G f parent hf hTr hInv a b
  have h := degree_eq_under_aut (externalGraph G f parent) s hs a
  rw [hab] at h
  exact h.symm

theorem external_has_edge (G : SimpleGraph V) (f : V → C) (parent : C → B)
    [Nontrivial B] (hf : Function.Surjective f) (hParent : Function.Surjective parent)
    (hConn : G.Preconnected) : ∃ a b, (externalGraph G f parent).Adj a b := by
  let Qb := blockGraph G (parent ∘ f)
  have hQb : Qb.Preconnected := quotient_preconnected G (parent ∘ f) (hParent.comp hf) hConn
  obtain ⟨b,c,hbc⟩ := exists_pair_ne B
  obtain ⟨p⟩ := hQb b c
  have hEdge : ∀ {x y : B}, Qb.Walk x y → x ≠ y → ∃ a b, Qb.Adj a b := by
    intro x y w hn
    cases w with
    | nil => exact False.elim (hn rfl)
    | cons h w => exact ⟨_,_,h⟩
  obtain ⟨b',c',h⟩ := hEdge p hbc
  obtain ⟨hne,x,y,hxy,hx,hy⟩ := h
  have hne' : parent (f x) ≠ parent (f y) := by
    change parent (f x) = b' at hx
    change parent (f y) = c' at hy
    rw [hx,hy]
    exact hne
  exact ⟨f x,f y,hne',x,y,hxy,rfl,rfl⟩

/-- Every cell has at least one external neighbor when the coarse
partition is nontrivial. In particular no block is terminal-free. -/
theorem external_neighbor (G : SimpleGraph V) (f : V → C) (parent : C → B)
    [Nontrivial B] (hf : Function.Surjective f) (hParent : Function.Surjective parent)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent) (hConn : G.Preconnected) (a : C) :
    ∃ b, (externalGraph G f parent).Adj a b := by
  obtain ⟨x,y,hxy⟩ := external_has_edge G f parent hf hParent hConn
  obtain ⟨s,hs,hxa⟩ := external_transitive G f parent hf hTr hInv x a
  have h := (hs x y).mpr hxy
  rw [hxa] at h
  exact ⟨s y,h⟩

/-- Fully specified physical terminal system on the actual external
cell graph. The path-routing stage only has to route opposite colors
according to pair. -/
structure System (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (Q : SimpleGraph C) (color : Terminal Q → Bool) where
  g : Arc Q → V × V
  pair : Terminal Q → Terminal Q
  injective : Function.Injective (endpoint Q g)
  external : ∀ t, G.Adj (endpoint Q g t) (endpoint Q g (mate Q t))
  labels : ∀ t, f (endpoint Q g t) = cell Q t
  differentBlocks : ∀ t, parent (cell Q t) ≠ parent (cell Q (mate Q t))
  valid : CircuitFusion.Valid (parent ∘ cell Q) color pair
  connected : ∀ S : Finset (Terminal Q), CircuitFusion.Closed (mate Q) S →
    CircuitFusion.Closed pair S → S = ∅ ∨ S = univ
  nonemptyBlock : ∀ b : B, ∃ t, parent (cell Q t) = b
  cap : Fintype.card (Terminal Q) ≤ 2*(Fintype.card C)^2

theorem exists_system [Nonempty V] [Nontrivial B]
    (G : SimpleGraph V) (f : V → C) (parent : C → B)
    (hf : Function.Surjective f) (hParent : Function.Surjective parent)
    (hConn : G.Preconnected)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : CoherentAction G f parent)
    (hSize : 4*(Fintype.card C)^4 < Fintype.card V)
    (color : Terminal (externalGraph G f parent) → Bool)
    (hBalance : ∀ b : B,
      Fintype.card (PairingInput.Fiber (parent ∘ cell (externalGraph G f parent)) color b false) =
      Fintype.card (PairingInput.Fiber (parent ∘ cell (externalGraph G f parent)) color b true)) :
    Nonempty (System G f parent (externalGraph G f parent) color) := by
  classical
  let Q := externalGraph G f parent
  have hQ : ∀ a b, Q.Adj a b → ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b :=
    fun _ _ h => h.2
  obtain ⟨g,hg,hDis⟩ := ExternalEdges.select_all_ordered G f hTr
    (fine_invariant G f parent hInv) Q.Adj hQ hSize
  have hG : ∀ i : Arc Q, G.Adj (g i).1 (g i).2 := fun i => (hg i).1
  have hF : ∀ i : Arc Q, f (g i).1 = i.val.1 ∧ f (g i).2 = i.val.2 :=
    fun i => (hg i).2
  have hDifferent : ∀ t : Terminal Q, parent (cell Q t) ≠ parent (cell Q (mate Q t)) :=
    fun t => (cell_edge Q t).1
  have hCoverage : ∀ x y, G.Adj x y → parent (f x) ≠ parent (f y) → Q.Adj (f x) (f y) :=
    fun x y hxy hn => ⟨hn,x,y,hxy,rfl,rfl⟩
  let Qb := blockGraph G (parent ∘ f)
  have hQb : Qb.Preconnected := quotient_preconnected G (parent ∘ f) (hParent.comp hf) hConn
  have hEdge : ∀ b c, Qb.Adj b c → ∃ t : Terminal Q,
      (parent ∘ cell Q) t = b ∧ (parent ∘ cell Q) (mate Q t) = c :=
    fun b c h => quotient_covered G f parent Q hCoverage b c h
  obtain ⟨p,hp,hCuts⟩ := PairingInput.pairing_of_connected_quotient Qb hQb
    (parent ∘ cell Q) color (mate Q) (mate_invol Q) (mate_ne Q) hEdge hBalance
  refine ⟨{ g := g
            pair := p
            injective := endpoint_injective G Q g hG hDis
            external := endpoint_edge G Q g hG
            labels := endpoint_cell Q f g hF
            differentBlocks := hDifferent
            valid := hp
            connected := hCuts
            nonemptyBlock := ?_
            cap := card_terminal_bound Q }⟩
  intro b
  obtain ⟨a,ha⟩ := hParent b
  obtain ⟨z,haz⟩ := external_neighbor G f parent hf hParent hTr hInv hConn a
  exact ⟨(⟨(a,z),haz⟩,false),ha⟩

end DenseLovasz.RoutingInput
