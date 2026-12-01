/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.OrbitAvoidance

@[expose] public section

/-! Instantiate the orbit-cover bound on a finite cell labeling.
Ordered cell pairs avoid any quotient by the swap involution. -/
namespace DenseLovasz.CellOrbits

open Finset OrbitAvoidance
open scoped Classical
universe u v
variable {V : Type u} {C : Type v}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def Aut (G : SimpleGraph V) (e : Equiv.Perm V) : Prop :=
  ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y

def Lift (G : SimpleGraph V) (f : V → C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) : Prop :=
  Aut G e ∧ ∀ x, f (e x) = s (f x)

def InvariantLabel (G : SimpleGraph V) (f : V → C) : Prop :=
  ∀ e : Equiv.Perm V, Aut G e → ∃ s : Equiv.Perm C, Lift G f e s

theorem lift_trans (G : SimpleGraph V) (f : V → C)
    (e g : Equiv.Perm V) (s t : Equiv.Perm C)
    (he : Lift G f e s) (hg : Lift G f g t) :
    Lift G f (e.trans g) (s.trans t) := by
  constructor
  · intro x y
    change G.Adj (g (e x)) (g (e y)) ↔ G.Adj x y
    exact (hg.1 (e x) (e y)).trans (he.1 x y)
  · intro x
    change f (g (e x)) = t (s (f x))
    rw [hg.2 (e x),he.2 x]

theorem lift_symm (G : SimpleGraph V) (f : V → C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s) :
    Lift G f e.symm s.symm := by
  constructor
  · intro x y
    have h := (he.1 (e.symm x) (e.symm y)).symm
    simpa only [Equiv.apply_symm_apply] using h
  · intro x
    apply s.injective
    rw [Equiv.apply_symm_apply,← he.2 (e.symm x),Equiv.apply_symm_apply]

def PairOrbit (G : SimpleGraph V) (f : V → C) (a b c d : C) : Prop :=
  ∃ (e : Equiv.Perm V) (s : Equiv.Perm C),
    Lift G f e s ∧ s a = c ∧ s b = d

theorem orbit_refl (G : SimpleGraph V) (f : V → C) (a b : C) :
    PairOrbit G f a b a b := by
  refine ⟨Equiv.refl V,Equiv.refl C,⟨?_,?_⟩,rfl,rfl⟩
  · intro x y
    exact Iff.rfl
  · intro x
    rfl

theorem orbit_shift (G : SimpleGraph V) (f : V → C) (a b c d : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s)
    (h : PairOrbit G f a b c d) : PairOrbit G f a b (s c) (s d) := by
  obtain ⟨g,t,hgt,ha,hb⟩ := h
  refine ⟨g.trans e,t.trans s,lift_trans G f g e t s hgt he,?_,?_⟩
  · change s (t a) = s c
    rw [ha]
  · change s (t b) = s d
    rw [hb]

theorem orbit_shift_iff (G : SimpleGraph V) (f : V → C) (a b c d : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s) :
    PairOrbit G f a b (s c) (s d) ↔ PairOrbit G f a b c d := by
  constructor
  · intro h
    have h' := orbit_shift G f a b (s c) (s d) e.symm s.symm
      (lift_symm G f e s he) h
    simpa only [Equiv.symm_apply_apply] using h'
  · exact orbit_shift G f a b c d e s he

def pairGraph (G : SimpleGraph V) (f : V → C) (a b : C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧
    ((f x = a ∧ f y = b) ∨ (f y = a ∧ f x = b))
  symm.symm _ _ h := ⟨h.1.symm,(h.2.elim Or.inr Or.inl)⟩
  loopless.irrefl _ h := G.irrefl h.1

def orbitGraph (G : SimpleGraph V) (f : V → C) (a b : C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧
    (PairOrbit G f a b (f x) (f y) ∨ PairOrbit G f a b (f y) (f x))
  symm.symm _ _ h := ⟨h.1.symm,(h.2.elim Or.inr Or.inl)⟩
  loopless.irrefl _ h := G.irrefl h.1

theorem orbitGraph_aut (G : SimpleGraph V) (f : V → C) (a b : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s) :
    Aut (orbitGraph G f a b) e := by
  intro x y
  change (G.Adj (e x) (e y) ∧
    (PairOrbit G f a b (f (e x)) (f (e y)) ∨
      PairOrbit G f a b (f (e y)) (f (e x)))) ↔
    (G.Adj x y ∧
      (PairOrbit G f a b (f x) (f y) ∨ PairOrbit G f a b (f y) (f x)))
  rw [he.2 x,he.2 y]
  exact and_congr (he.1 x y) (or_congr
    (orbit_shift_iff G f a b (f x) (f y) e s he)
    (orbit_shift_iff G f a b (f y) (f x) e s he))

theorem pull_pair (G : SimpleGraph V) (f : V → C) (a b c d : C)
    (e : Equiv.Perm V) (s : Equiv.Perm C) (he : Lift G f e s)
    (ha : s a = c) (hb : s b = d) (x y : V)
    (h : (pairGraph G f c d).Adj x y) :
    (pairGraph G f a b).Adj (e.symm x) (e.symm y) := by
  have hAdj : G.Adj (e.symm x) (e.symm y) := by
    apply (he.1 (e.symm x) (e.symm y)).mp
    simpa only [Equiv.apply_symm_apply] using h.1
  have hLabel (z : V) (i j : C) (hi : s i = j) (hz : f z = j) :
      f (e.symm z) = i := by
    apply s.injective
    rw [← he.2 (e.symm z),Equiv.apply_symm_apply,hz,hi]
  refine ⟨hAdj,?_⟩
  rcases h.2 with h|h
  · exact Or.inl ⟨hLabel x a c ha h.1,hLabel y b d hb h.2⟩
  · exact Or.inr ⟨hLabel y a c ha h.1,hLabel x b d hb h.2⟩

/-- An external edge of a specified ordered cell pair avoiding F.
Only the finite labeling and its equivariance are assumed. -/
theorem cell_pair_avoiding (G : SimpleGraph V) (f : V → C)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) (a b : C)
    (hEdge : ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b)
    (F : Finset V) (hSize : 2*(Fintype.card C)^2*F.card < Fintype.card V) :
    ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b ∧ x ∉ F ∧ y ∉ F := by
  classical
  let I := {p : C × C // PairOrbit G f a b p.1 p.2}
  letI : Fintype I := Fintype.ofFinite I
  let H := orbitGraph G f a b
  let E := pairGraph G f a b
  have hTrH : ∀ x y : V, ∃ e : Equiv.Perm V,
      (∀ a b, H.Adj (e a) (e b) ↔ H.Adj a b) ∧ e x = y := by
    intro x y
    obtain ⟨e,he,hxy⟩ := hTr x y
    obtain ⟨s,hs⟩ := hInv e he
    exact ⟨e,orbitGraph_aut G f a b e s hs,hxy⟩
  have hEdgeH : ∃ x y, H.Adj x y := by
    obtain ⟨x,y,hxy,hx,hy⟩ := hEdge
    refine ⟨x,y,hxy,Or.inl ?_⟩
    rw [hx,hy]
    exact orbit_refl G f a b
  obtain ⟨d,hd,hReg⟩ := positive_regular_of_transitive H hTrH hEdgeH
  have hExists (i : I) : ∃ (e : Equiv.Perm V) (s : Equiv.Perm C),
      Lift G f e s ∧ s a = i.val.1 ∧ s b = i.val.2 := i.property
  choose e s he ha hb using hExists
  let copies : I → SimpleGraph V := fun i => pairGraph G f i.val.1 i.val.2
  have hUnion : ∀ x y, H.Adj x y → ∃ i, (copies i).Adj x y := by
    intro x y h
    have hAdj := h.1
    rcases h.2 with hxy|hyx
    · exact ⟨⟨(f x,f y),hxy⟩,hAdj,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨(f y,f x),hyx⟩,hAdj,Or.inr ⟨rfl,rfl⟩⟩
  have hPull : ∀ i x y, (copies i).Adj x y →
      E.Adj ((e i).symm x) ((e i).symm y) := by
    intro i x y h
    exact pull_pair G f a b i.val.1 i.val.2 (e i) (s i) (he i) (ha i) (hb i) x y h
  have hCard : Fintype.card I ≤ (Fintype.card C)^2 := by
    have hh := Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    simpa only [Fintype.card_prod,pow_two] using hh
  have hSize' : 2*(Fintype.card I)*F.card < Fintype.card V :=
    (Nat.mul_le_mul_right F.card (Nat.mul_le_mul_left 2 hCard)).trans_lt hSize
  obtain ⟨x,y,hxy,hx,hy⟩ := edge_avoiding H E d hd hReg copies e hUnion hPull F hSize'
  rcases hxy.2 with h|h
  · exact ⟨x,y,hxy.1,h.1,h.2,hx,hy⟩
  · exact ⟨y,x,hxy.1.symm,h.1,h.2,hy,hx⟩

end DenseLovasz.CellOrbits
