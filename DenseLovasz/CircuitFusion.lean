/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-! Alternating-circuit fusion using finite cut parity rather than
walk rotation or permutation cycle enumeration.
The external and local pairings are fixed-point-free involutions. -/
namespace DenseLovasz.CircuitFusion
open Finset
open scoped Classical
universe u v
variable {T : Type u} [DecidableEq T]

def Closed (p : T → T) (S : Finset T) : Prop :=
  ∀ x ∈ S, p x ∈ S

theorem closed_inter (p : T → T) {S A : Finset T}
    (hS : Closed p S) (hA : Closed p A) : Closed p (S ∩ A) := by
  intro x hx
  have h := mem_inter.mp hx
  exact mem_inter.mpr ⟨hS x h.1,hA x h.2⟩

theorem outside_closed (p : T → T) (hp : Function.Involutive p)
    {S : Finset T} (hS : Closed p S) {x : T} (hx : x ∉ S) :
    p x ∉ S := by
  intro h
  exact hx (by simpa only [hp x] using hS (p x) h)

theorem closed_compl [Fintype T] (p : T → T) (hp : Function.Involutive p)
    {S : Finset T} (hS : Closed p S) : Closed p Sᶜ := by
  intro x hx
  exact mem_compl.mpr (outside_closed p hp hS (mem_compl.mp hx))

/-- A finite set preserved by a fixed-point-free involution has even
cardinality. This proof removes its two-element pairs directly. -/
theorem closed_even (p : T → T) (hp : Function.Involutive p)
    (hNo : ∀ x, p x ≠ x) (S : Finset T) (hS : Closed p S) :
    ∃ k : ℕ, S.card = 2*k := by
  classical
  have aux : ∀ n : ℕ, ∀ A : Finset T, A.card = n →
      Closed p A → ∃ k : ℕ, A.card = 2*k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hCard hA
      by_cases hEmpty : A = ∅
      · exact ⟨0,by simp [hEmpty]⟩
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
      have hpx := hA x hx
      have hx' : p x ∈ A.erase x := mem_erase.mpr ⟨hNo x,hpx⟩
      let R := (A.erase x).erase (p x)
      have h1 := card_erase_add_one hx
      have h2 := card_erase_add_one hx'
      have hRcard : R.card+2 = A.card := by
        change ((A.erase x).erase (p x)).card+2 = A.card
        omega
      have hR : Closed p R := by
        intro z hz
        have hz1 := mem_erase.mp hz
        have hz2 := mem_erase.mp hz1.2
        have hNotX : p z ≠ x := by
          intro h
          apply hz1.1
          simpa only [hp z] using congrArg p h
        have hNotPX : p z ≠ p x := fun h => hz2.1 (hp.injective h)
        exact mem_erase.mpr ⟨hNotPX,mem_erase.mpr ⟨hNotX,hA z hz2.2⟩⟩
      obtain ⟨k,hk⟩ := ih R.card (by omega) R rfl hR
      exact ⟨k+1,by omega⟩
  exact aux S.card S rfl hS

/-- A set closed under the external matching cannot have exactly one
vertex whose local partner is outside the set. -/
theorem one_escape_impossible (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (S : Finset T) (hE : Closed e S) (x : T)
    (hx : x ∈ S) (hpx : p x ∉ S)
    (hRest : ∀ z ∈ S, z ≠ x → p z ∈ S) : False := by
  classical
  have hErase : Closed p (S.erase x) := by
    intro z hz
    have hh := mem_erase.mp hz
    have hn : p z ≠ x := by
      intro h
      apply hpx
      have heq : z = p x := by simpa only [hp z] using congrArg p h
      exact heq ▸ hh.2
    exact mem_erase.mpr ⟨hn,hRest z hh.2 hh.1⟩
  obtain ⟨a,ha⟩ := closed_even e he heNo S hE
  obtain ⟨b,hb⟩ := closed_even p hp hpNo (S.erase x) hErase
  have hc := card_erase_add_one hx
  omega

/-- Restrict a new closed cut to an old closed side A. If the only
possible changes of local partners inside A concern one old pair
{x,p x}, parity forces the restriction to be old-closed as well. -/
theorem closed_inter_two_exceptions (e p q : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (A S : Finset T) (hEA : Closed e A) (hPA : Closed p A)
    (hES : Closed e S) (hQS : Closed q S) (x : T)
    (hAgree : ∀ z ∈ A, z ≠ x → z ≠ p x → q z = p z) :
    Closed p (A ∩ S) := by
  classical
  let W := A ∩ S
  have hEW : Closed e W := closed_inter e hEA hES
  have hNormal (z : T) (hz : z ∈ W) (h1 : z ≠ x) (h2 : z ≠ p x) :
      p z ∈ W := by
    have hh := mem_inter.mp hz
    have hq := hQS z hh.2
    rw [hAgree z hh.1 h1 h2] at hq
    exact mem_inter.mpr ⟨hPA z hh.1,hq⟩
  have hPair : x ∈ W ↔ p x ∈ W := by
    constructor
    · intro hx
      by_contra hn
      apply one_escape_impossible e p he hp heNo hpNo W hEW x hx hn
      intro z hz hne
      exact hNormal z hz hne (fun h => hn (h ▸ hz))
    · intro hx
      by_contra hn
      have hOut : p (p x) ∉ W := by simpa only [hp x] using hn
      apply one_escape_impossible e p he hp heNo hpNo W hEW (p x) hx hOut
      intro z hz hne
      exact hNormal z hz (fun h => hn (h ▸ hz)) hne
  intro z hz
  by_cases hzx : z = x
  · subst z
    exact hPair.mp hz
  by_cases hzpx : z = p x
  · rw [hzpx,hp x]
    exact hPair.mpr (hzpx ▸ hz)
  exact hNormal z hz hzx hzpx

/-- Conjugating a local pairing by a transposition swaps its partners.
Use a transposition between two terminals in the same block and of
the same color. -/
def switch (p : T → T) (x y z : T) : T :=
  Equiv.swap x y (p (Equiv.swap x y z))

theorem switch_invol (p : T → T) (hp : Function.Involutive p) (x y : T) :
    Function.Involutive (switch p x y) := by
  intro z
  simp only [switch, Equiv.swap_apply_self]
  rw [hp (Equiv.swap x y z), Equiv.swap_apply_self]

theorem switch_other (p : T → T) (hp : Function.Involutive p)
    (x y z : T) (hx : z ≠ x) (hy : z ≠ y)
    (hpx : z ≠ p x) (hpy : z ≠ p y) :
    switch p x y z = p z := by
  have h1 : p z ≠ x := by
    intro h
    exact hpx (by simpa only [hp z] using congrArg p h)
  have h2 : p z ≠ y := by
    intro h
    exact hpy (by simpa only [hp z] using congrArg p h)
  unfold switch
  rw [Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem switch_at_left (p : T → T) (x y : T)
    (h1 : p y ≠ x) (h2 : p y ≠ y) : switch p x y x = p y := by
  unfold switch
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A swap of terminals carrying equal labels preserves every label. -/
theorem swap_preserves {B : Type v} (f : T → B) (x y : T)
    (h : f x = f y) (z : T) : f (Equiv.swap x y z) = f z := by
  by_cases hz : z = x
  · subst z
    rw [Equiv.swap_apply_left,h]
  by_cases hz' : z = y
  · subst z
    rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hz hz']

structure Valid {B : Type v} (block : T → B) (color : T → Bool)
    (p : T → T) : Prop where
  invol : Function.Involutive p
  within : ∀ x, block (p x) = block x
  flip : ∀ x, color (p x) ≠ color x

theorem Valid.nofix {B : Type v} {block : T → B} {color : T → Bool}
    {p : T → T} (h : Valid block color p) (x : T) : p x ≠ x :=
  fun he => h.flip x (congrArg color he)

theorem switch_valid {B : Type v} (block : T → B) (color : T → Bool)
    (p : T → T) (hp : Valid block color p) (x y : T)
    (hb : block x = block y) (hc : color x = color y) :
    Valid block color (switch p x y) := by
  refine ⟨switch_invol p hp.invol x y,?_,?_⟩
  · intro z
    unfold switch
    rw [swap_preserves block x y hb, hp.within, swap_preserves block x y hb]
  · intro z
    unfold switch
    rw [swap_preserves color x y hc]
    have h := hp.flip (Equiv.swap x y z)
    rw [swap_preserves color x y hc] at h
    exact h

variable [Fintype T]

noncomputable def cuts (e p : T → T) : Finset (Finset T) :=
  univ.filter fun S => Closed e S ∧ Closed p S

/-- If x and y belong to opposite sides of an old closed cut, every
new common closed cut is still old-closed. This is the no-splitting
part of the two-circuit fusion argument. -/
theorem new_closed_old_closed (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (A S : Finset T) (hEA : Closed e A) (hPA : Closed p A)
    (hES : Closed e S) (x y : T) (hx : x ∈ A) (hy : y ∉ A)
    (hNew : Closed (switch p x y) S) : Closed p S := by
  classical
  have hpx := hPA x hx
  have hpy := outside_closed p hp hPA hy
  have h1 : Closed p (A ∩ S) := by
    apply closed_inter_two_exceptions e p (switch p x y) he hp heNo hpNo
      A S hEA hPA hES hNew x
    intro z hz hzx hzpx
    exact switch_other p hp x y z hzx (fun h => hy (h ▸ hz))
      hzpx (fun h => hpy (h ▸ hz))
  have h2 : Closed p (Aᶜ ∩ S) := by
    apply closed_inter_two_exceptions e p (switch p x y) he hp heNo hpNo
      Aᶜ S (closed_compl e he hEA) (closed_compl p hp hPA) hES hNew y
    intro z hz hzy hzpy
    exact switch_other p hp x y z
      (fun h => (mem_compl.mp hz) (h.symm ▸ hx)) hzy
      (fun h => (mem_compl.mp hz) (h.symm ▸ hpx)) hzpy
  intro z hz
  by_cases hzA : z ∈ A
  · exact (mem_inter.mp (h1 z (mem_inter.mpr ⟨hzA,hz⟩))).2
  · exact (mem_inter.mp (h2 z (mem_inter.mpr ⟨mem_compl.mpr hzA,hz⟩))).2

/-- The old cut A is destroyed and no new common closed cut is created.
The number of closed cuts strictly decreases. -/
theorem switch_decreases (e p : T → T)
    (he : Function.Involutive e) (hp : Function.Involutive p)
    (heNo : ∀ x, e x ≠ x) (hpNo : ∀ x, p x ≠ x)
    (A : Finset T) (hEA : Closed e A) (hPA : Closed p A)
    (x y : T) (hx : x ∈ A) (hy : y ∉ A) :
    (cuts e (switch p x y)).card < (cuts e p).card := by
  classical
  have hOld : A ∈ cuts e p := mem_filter.mpr ⟨mem_univ _,hEA,hPA⟩
  have hpy := outside_closed p hp hPA hy
  have hpyx : p y ≠ x := fun h => hpy (h.symm ▸ hx)
  have hLost : A ∉ cuts e (switch p x y) := by
    intro h
    have hh := (mem_filter.mp h).2.2 x hx
    rw [switch_at_left p x y hpyx (hpNo y)] at hh
    exact hpy hh
  have hSub : cuts e (switch p x y) ⊆ (cuts e p).erase A := by
    intro S hS
    have hh := (mem_filter.mp hS).2
    refine mem_erase.mpr ⟨fun h => hLost (h ▸ hS),mem_filter.mpr ⟨mem_univ _,hh.1,?_⟩⟩
    exact new_closed_old_closed e p he hp heNo hpNo A S hEA hPA hh.1 x y hx hy hh.2
  have hCard := card_le_card hSub
  have hErase := card_erase_add_one hOld
  omega

/-- Abstract connected assembly. The quotient-connectivity condition
is independent of p: any subset closed under external edges and under
entire block fibers must be trivial. Starting from a blockwise matching
that flips colors, a single alternating circuit exists with the same
block and color constraints. The conclusion is the closed-cut
characterization of a connected union of the two matchings. -/
theorem exists_connected_pairing {B : Type v} (block : T → B)
    (color : T → Bool) (e : T → T)
    (he : Function.Involutive e) (heNo : ∀ x, e x ≠ x)
    (hGlobal : ∀ S : Finset T, Closed e S →
      (∀ x ∈ S, ∀ y, block x = block y → y ∈ S) →
      S = ∅ ∨ S = univ)
    (p0 : T → T) (hp0 : Valid block color p0) :
    ∃ p : T → T, Valid block color p ∧
      ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ := by
  classical
  have aux : ∀ n : ℕ, ∀ p : T → T, Valid block color p →
      (cuts e p).card = n →
      ∃ q : T → T, Valid block color q ∧
        ∀ S : Finset T, Closed e S → Closed q S → S = ∅ ∨ S = univ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp hn
      by_cases hDone : ∀ S : Finset T, Closed e S → Closed p S → S = ∅ ∨ S = univ
      · exact ⟨p,hp,hDone⟩
      have hBad : ∃ S : Finset T, Closed e S ∧ Closed p S ∧
          ¬ (S = ∅ ∨ S = univ) := by
        by_contra h
        apply hDone
        intro S hES hPS
        by_contra hS
        exact h ⟨S,hES,hPS,hS⟩
      obtain ⟨A,hEA,hPA,hA⟩ := hBad
      have hMix : ∃ x ∈ A, ∃ y, y ∉ A ∧ block x = block y := by
        by_contra h
        apply hA
        apply hGlobal A hEA
        intro x hx y hxy
        by_contra hy
        exact h ⟨x,hx,y,hy,hxy⟩
      obtain ⟨x,hx,y,hy,hxy⟩ := hMix
      have hChoice : ∃ z, z ∉ A ∧ block x = block z ∧ color x = color z := by
        by_cases hColor : color x = color y
        · exact ⟨y,hy,hxy,hColor⟩
        refine ⟨p y,outside_closed p hp.invol hPA hy,hxy.trans (hp.within y).symm,?_⟩
        have hFlip := hp.flip y
        cases h1 : color x <;> cases h2 : color y <;> cases h3 : color (p y) <;> simp_all
      obtain ⟨z,hz,hBlock,hColor⟩ := hChoice
      let q := switch p x z
      have hq : Valid block color q := switch_valid block color p hp x z hBlock hColor
      have hDecrease := switch_decreases e p he hp.invol heNo hp.nofix A hEA hPA x z hx hz
      change (cuts e q).card < (cuts e p).card at hDecrease
      exact ih (cuts e q).card (by omega) q hq rfl
  exact aux (cuts e p0).card p0 hp0 rfl

end DenseLovasz.CircuitFusion
