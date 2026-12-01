/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.CellOrbits

@[expose] public section

/-! Finite partition labels and induced cell permutations. Independent
of the global structural chain. -/
namespace DenseLovasz.InvariantLabels

open Finset CellOrbits
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def Covers (P : Finset (Finset V)) : Prop :=
  ∀ x : V, ∃ A ∈ P, x ∈ A

def Separated (P : Finset (Finset V)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

def Preserved (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  ∀ e : Equiv.Perm V, Aut G e →
    ∀ A ∈ P, A.map e.toEmbedding ∈ P

noncomputable def label (P : Finset (Finset V)) (hC : Covers P) (x : V) : P :=
  ⟨Classical.choose (hC x),(Classical.choose_spec (hC x)).1⟩

theorem label_mem (P : Finset (Finset V)) (hC : Covers P) (x : V) :
    x ∈ (label P hC x).val := (Classical.choose_spec (hC x)).2

theorem label_unique (P : Finset (Finset V)) (hC : Covers P)
    (hD : Separated P) (x : V) (A : P) (hx : x ∈ A.val) :
    label P hC x = A := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp
    (hD _ (label P hC x).property _ A.property hn) (label_mem P hC x) hx

theorem label_surjective (P : Finset (Finset V)) (hC : Covers P)
    (hD : Separated P) (hN : ∀ A ∈ P, A.Nonempty) :
    Function.Surjective (label P hC) := by
  intro A
  obtain ⟨x,hx⟩ := hN A.val A.property
  exact ⟨x,label_unique P hC hD x A hx⟩

theorem map_mem_perm (e : Equiv.Perm V) (A : Finset V) (x : V) :
    e x ∈ A.map e.toEmbedding ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_map.mp h
    have hxy : y = x := e.injective he
    exact hxy ▸ hy
  · intro h
    exact mem_map.mpr ⟨x,h,rfl⟩

theorem map_injective_perm (e : Equiv.Perm V) :
    Function.Injective (fun A : Finset V => A.map e.toEmbedding) := by
  intro A B h
  change A.map e.toEmbedding = B.map e.toEmbedding at h
  apply Finset.ext
  intro x
  rw [← map_mem_perm e A x,← map_mem_perm e B x,h]

/-- Transporting cells by any automorphism gives a permutation of the
finite subtype of cells. -/
noncomputable def cellPerm (G : SimpleGraph V) (P : Finset (Finset V))
    (hP : Preserved G P) (e : Equiv.Perm V) (he : Aut G e) :
    Equiv.Perm P := by
  classical
  let s : P → P := fun A => ⟨A.val.map e.toEmbedding,hP e he A.val A.property⟩
  have hi : Function.Injective s := by
    intro A B h
    apply Subtype.ext
    apply map_injective_perm e
    exact congrArg Subtype.val h
  exact Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hi,rfl⟩)

theorem cellPerm_val (G : SimpleGraph V) (P : Finset (Finset V))
    (hP : Preserved G P) (e : Equiv.Perm V) (he : Aut G e) (A : P) :
    (cellPerm G P hP e he A).val = A.val.map e.toEmbedding := rfl

/-- The actual cell labeling satisfies the hypothesis of the
orbit-avoidance machinery of CellOrbits. -/
theorem label_invariant (G : SimpleGraph V) (P : Finset (Finset V))
    (hC : Covers P) (hD : Separated P) (hP : Preserved G P) :
    InvariantLabel G (label P hC) := by
  intro e he
  refine ⟨cellPerm G P hP e he,he,?_⟩
  intro x
  apply label_unique P hC hD
  rw [cellPerm_val]
  exact (map_mem_perm e (label P hC x).val x).mpr (label_mem P hC x)

end DenseLovasz.InvariantLabels
