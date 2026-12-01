/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.CellOrbits

@[expose] public section

/-! Transport one reference bipartition coherently to every coarse
block. This module is independent of the robust expansion engine.
The stabilizer hypothesis is exactly preservation up to a global
flip of the reference two sides. -/
namespace DenseLovasz.CoherentRefinement
open CellOrbits
open scoped Classical
universe u v
variable {V : Type u} {B : Type v}
variable [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

def flipBit (b x : Bool) : Bool := if b then !x else x

theorem flipBit_invol (b x : Bool) : flipBit b (flipBit b x) = x := by
  cases b <;> cases x <;> rfl

/-- Block permutation with a separately allowed flip over each block. -/
def fiberPerm (s : Equiv.Perm B) (h : B → Bool) : Equiv.Perm (B × Bool) where
  toFun x := (s x.1, flipBit (h x.1) x.2)
  invFun x := (s.symm x.1, flipBit (h (s.symm x.1)) x.2)
  left_inv x := by
    rcases x with ⟨b,i⟩
    simp [flipBit_invol]
  right_inv x := by
    rcases x with ⟨b,i⟩
    simp [flipBit_invol]

theorem fiberPerm_parent (s : Equiv.Perm B) (h : B → Bool)
    (a b : B × Bool) :
    (fiberPerm s h a).1 = (fiberPerm s h b).1 ↔ a.1 = b.1 := by
  change s a.1 = s b.1 ↔ a.1 = b.1
  exact s.injective.eq_iff

/-- Transport data from one reference block to every block. -/
structure Transport (G : SimpleGraph V) (f : V → B) (b0 : B) where
  perm : B → Equiv.Perm V
  action : B → Equiv.Perm B
  lift : ∀ b, Lift G f (perm b) (action b)
  base : ∀ b, action b b0 = b

theorem exists_transport (G : SimpleGraph V) (f : V → B)
    (hf : Function.Surjective f) (b0 : B)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f) :
    Nonempty (Transport G f b0) := by
  classical
  obtain ⟨x,hx⟩ := hf b0
  have h : ∀ b : B, ∃ (e : Equiv.Perm V) (s : Equiv.Perm B),
      Lift G f e s ∧ s b0 = b := by
    intro b
    obtain ⟨y,hy⟩ := hf b
    obtain ⟨e,he,hxy⟩ := hTr x y
    obtain ⟨s,hs⟩ := hInv e he
    refine ⟨e,s,hs,?_⟩
    have hh := hs.2 x
    rw [hxy,hy,hx] at hh
    exact hh.symm
  choose e s he hs using h
  exact ⟨⟨e,s,he,hs⟩⟩

theorem preimage_label {G : SimpleGraph V} {f : V → B}
    (e : Equiv.Perm V) (s : Equiv.Perm B) (he : Lift G f e s) (x : V) :
    f (e.symm x) = s.symm (f x) := by
  apply s.injective
  rw [Equiv.apply_symm_apply,← he.2 (e.symm x),Equiv.apply_symm_apply]

/-- The transported label uses the inverse of the chosen block
transport; it never relies on independently chosen cuts. -/
def half {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool) (x : V) : Bool :=
  c ((D.perm (f x)).symm x)

def fine {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool) (x : V) : B × Bool :=
  (f x,half D c x)

theorem transported_half {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool) (b : B) (x : V) (hx : f x = b0) :
    fine D c (D.perm b x) = (b,c x) := by
  have hLabel : f (D.perm b x) = b := by
    rw [(D.lift b).2 x,hx,D.base b]
  unfold fine half
  rw [hLabel,Equiv.symm_apply_apply]

theorem fine_surjective {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool)
    (hSides : ∀ i : Bool, ∃ x : V, f x = b0 ∧ c x = i) :
    Function.Surjective (fine D c) := by
  rintro ⟨b,i⟩
  obtain ⟨x,hx,hc⟩ := hSides i
  exact ⟨D.perm b x,(transported_half D c b x hx).trans (by rw [hc])⟩

/-- Stabilizer invariance of the reference labeling forces equivariance
of the transported fine labeling over every original automorphism. -/
theorem fine_action {G : SimpleGraph V} {f : V → B} {b0 : B}
    (D : Transport G f b0) (c : V → Bool)
    (hStab : ∀ (e : Equiv.Perm V) (s : Equiv.Perm B),
      Lift G f e s → s b0 = b0 →
      ∃ i : Bool, ∀ x : V, f x = b0 → c (e x) = flipBit i (c x))
    (e : Equiv.Perm V) (s : Equiv.Perm B) (he : Lift G f e s) :
    ∃ t : Equiv.Perm (B × Bool), Lift G (fine D c) e t ∧
      ∀ a b, (t a).1 = (t b).1 ↔ a.1 = b.1 := by
  classical
  let g : B → Equiv.Perm V := fun b =>
    ((D.perm b).trans e).trans (D.perm (s b)).symm
  let r : B → Equiv.Perm B := fun b =>
    ((D.action b).trans s).trans (D.action (s b)).symm
  have hg : ∀ b, Lift G f (g b) (r b) := by
    intro b
    exact lift_trans G f _ _ _ _
      (lift_trans G f _ _ _ _ (D.lift b) he)
      (lift_symm G f _ _ (D.lift (s b)))
  have hr : ∀ b, r b b0 = b0 := by
    intro b
    change (D.action (s b)).symm (s (D.action b b0)) = b0
    rw [D.base b]
    apply (D.action (s b)).injective
    rw [Equiv.apply_symm_apply,D.base (s b)]
  have hFlip : ∀ b, ∃ i : Bool, ∀ x : V, f x = b0 →
      c (g b x) = flipBit i (c x) :=
    fun b => hStab (g b) (r b) (hg b) (hr b)
  choose i hi using hFlip
  refine ⟨fiberPerm s i,⟨he.1,?_⟩,fiberPerm_parent s i⟩
  intro v
  let b := f v
  let x := (D.perm b).symm v
  have hx : f x = b0 := by
    change f ((D.perm b).symm v) = b0
    rw [preimage_label (D.perm b) (D.action b) (D.lift b)]
    change (D.action b).symm b = b0
    apply (D.action b).injective
    rw [Equiv.apply_symm_apply,D.base b]
  have hLabel : f (e v) = s b := he.2 v
  have hv : D.perm b x = v := Equiv.apply_symm_apply (D.perm b) v
  have h := hi b x hx
  change c ((D.perm (s b)).symm (e (D.perm b x))) = flipBit (i b) (c x) at h
  rw [hv] at h
  change (f (e v),c ((D.perm (f (e v))).symm (e v))) =
      (s b,flipBit (i b) (c x))
  rw [hLabel,h]

/-- Global coherent two-cell refinement, with the local transports
retained for routing and graph isomorphism transport. -/
theorem exists_coherent_refinement (G : SimpleGraph V) (f : V → B) (b0 : B)
    (hf : Function.Surjective f)
    (hTr : ∀ x y : V, ∃ e : Equiv.Perm V, Aut G e ∧ e x = y)
    (hInv : InvariantLabel G f)
    (c : V → Bool)
    (hSides : ∀ i : Bool, ∃ x : V, f x = b0 ∧ c x = i)
    (hStab : ∀ (e : Equiv.Perm V) (s : Equiv.Perm B),
      Lift G f e s → s b0 = b0 →
      ∃ i : Bool, ∀ x : V, f x = b0 → c (e x) = flipBit i (c x)) :
    ∃ D : Transport G f b0, Function.Surjective (fine D c) ∧
      ∀ e : Equiv.Perm V, Aut G e →
        ∃ t : Equiv.Perm (B × Bool), Lift G (fine D c) e t ∧
          ∀ a b, (t a).1 = (t b).1 ↔ a.1 = b.1 := by
  obtain ⟨D⟩ := exists_transport G f hf b0 hTr hInv
  refine ⟨D,fine_surjective D c hSides,?_⟩
  intro e he
  obtain ⟨s,hs⟩ := hInv e he
  exact fine_action D c hStab e s hs

end DenseLovasz.CoherentRefinement
