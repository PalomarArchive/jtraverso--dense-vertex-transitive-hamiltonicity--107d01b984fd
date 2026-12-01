/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.Islands

@[expose] public section

/-! Canonical partition bookkeeping for the fixed-budget island argument.
No graph-specific estimate is assumed in the partition cardinal identities. -/

namespace DenseLovasz.Refinement
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cell (P : Setoid V) (x : V) : Finset V :=
  univ.filter (P.r x)

theorem mem_cell (P : Setoid V) (x y : V) :
    y ∈ cell P x ↔ P.r x y := by
  simp [cell]

theorem self_mem_cell (P : Setoid V) (x : V) : x ∈ cell P x :=
  (mem_cell P x x).mpr (P.iseqv.refl x)

theorem cell_eq_of_rel (P : Setoid V) {x y : V} (h : P.r x y) :
    cell P x = cell P y := by
  ext z
  simp only [mem_cell]
  exact ⟨fun hz => P.iseqv.trans (P.iseqv.symm h) hz,
    fun hz => P.iseqv.trans h hz⟩

noncomputable def blocks (P : Setoid V) : Finset (Finset V) :=
  univ.image (cell P)

theorem cell_mem_blocks (P : Setoid V) (x : V) : cell P x ∈ blocks P :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

theorem exists_cell_of_mem (P : Setoid V) {B : Finset V} (hB : B ∈ blocks P) :
    ∃ x, cell P x = B := by
  obtain ⟨x,_,hx⟩ := mem_image.mp hB
  exact ⟨x,hx⟩

theorem block_nonempty (P : Setoid V) {B : Finset V} (hB : B ∈ blocks P) :
    B.Nonempty := by
  obtain ⟨x,rfl⟩ := exists_cell_of_mem P hB
  exact ⟨x,self_mem_cell P x⟩

theorem mem_block_iff (P : Setoid V) {B : Finset V} (hB : B ∈ blocks P) (x : V) :
    x ∈ B ↔ B = cell P x := by
  obtain ⟨y,rfl⟩ := exists_cell_of_mem P hB
  exact ⟨fun hx => cell_eq_of_rel P ((mem_cell P y x).mp hx),
    fun h => h.symm ▸ self_mem_cell P x⟩

/-- Every point of T contributes once to the sum of its fiber sizes. -/
theorem sum_fiber_card (P : Setoid V) (T : Finset V) :
    (∑ B ∈ blocks P, (T.filter fun v => v ∈ B).card) = T.card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ T, (1 : ℕ) := by
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single (cell P x)]
      · simp [self_mem_cell]
      · intro B hB hne
        have hNot : x ∉ B := fun hx => hne ((mem_block_iff P hB x).mp hx)
        simp [hNot]
      · exact fun h => False.elim (h (cell_mem_blocks P x))
    _ = _ := by simp

theorem sum_block_card (P : Setoid V) :
    (∑ B ∈ blocks P, B.card) = Fintype.card V := by
  classical
  simpa only [filter_mem_eq_inter, univ_inter, card_univ] using
    (sum_fiber_card P (univ : Finset V))

def Refines (Q P : Setoid V) : Prop :=
  ∀ x y, Q.r x y → P.r x y

theorem cell_subset (P Q : Setoid V) (h : Refines Q P) (x : V) :
    cell Q x ⊆ cell P x := by
  intro y hy
  exact (mem_cell P x y).mpr (h x y ((mem_cell Q x y).mp hy))

noncomputable def children (Q : Setoid V) (B : Finset V) : Finset (Finset V) :=
  (blocks Q).filter fun C => C ⊆ B

theorem children_nonempty (P Q : Setoid V) (h : Refines Q P)
    {B : Finset V} (hB : B ∈ blocks P) : (children Q B).Nonempty := by
  obtain ⟨x,rfl⟩ := exists_cell_of_mem P hB
  exact ⟨cell Q x,mem_filter.mpr ⟨cell_mem_blocks Q x,cell_subset P Q h x⟩⟩

/-- A child cell is contained in exactly one old cell. -/
theorem child_parent_iff (P Q : Setoid V) (h : Refines Q P)
    {C : Finset V} {B : Finset V} (hB : B ∈ blocks P)
    (x : V) (hx : cell Q x = C) :
    C ⊆ B ↔ B = cell P x := by
  constructor
  · intro hs
    apply (mem_block_iff P hB x).mp
    exact hs (hx ▸ self_mem_cell Q x)
  · rintro rfl
    exact hx ▸ cell_subset P Q h x

theorem sum_children_card (P Q : Setoid V) (h : Refines Q P) :
    (∑ B ∈ blocks P, (children Q B).card) = (blocks Q).card := by
  classical
  simp only [children,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ C ∈ blocks Q, (1 : ℕ) := by
      apply sum_congr rfl
      intro C hC
      obtain ⟨x,hx⟩ := exists_cell_of_mem Q hC
      rw [sum_eq_single (cell P x)]
      · have hSub : C ⊆ cell P x := hx ▸ cell_subset P Q h x
        simp [hSub]
      · intro B hB hne
        have hn : ¬ C ⊆ B := fun hs =>
          hne ((child_parent_iff P Q h hB x hx).mp hs)
        simp [hn]
      · exact fun hn => False.elim (hn (cell_mem_blocks P x))
    _ = _ := by simp

/-- Local branching is paid for by the global increase in the number of blocks. -/
theorem children_budget (P Q : Setoid V) (h : Refines Q P)
    {B : Finset V} (hB : B ∈ blocks P) :
    (children Q B).card + (blocks P).card ≤ (blocks Q).card + 1 := by
  classical
  have hRest : ((blocks P).erase B).card ≤
      ∑ A ∈ (blocks P).erase B, (children Q A).card := by
    calc
      _ = ∑ _A ∈ (blocks P).erase B, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro A hA
        exact card_pos.mpr (children_nonempty P Q h (mem_erase.mp hA).2)
  have hSum := sum_erase_add (s := blocks P) (f := fun A => (children Q A).card) hB
  have hCard := card_erase_add_one hB
  have hTot := sum_children_card P Q h
  omega

/-- Strict refinement increases block count. -/
theorem strict_refinement_card (P Q : Setoid V) (h : Refines Q P)
    (x y : V) (hxy : P.r x y) (hNot : ¬ Q.r x y) :
    (blocks P).card < (blocks Q).card := by
  classical
  let B := cell P x
  have hB : B ∈ blocks P := cell_mem_blocks P x
  have hx : cell Q x ∈ children Q B :=
    mem_filter.mpr ⟨cell_mem_blocks Q x,cell_subset P Q h x⟩
  have hy : cell Q y ∈ children Q B := by
    refine mem_filter.mpr ⟨cell_mem_blocks Q y,?_⟩
    change cell Q y ⊆ cell P x
    rw [cell_eq_of_rel P hxy]
    exact cell_subset P Q h y
  have hNe : cell Q x ≠ cell Q y := by
    intro he
    apply hNot
    apply (mem_cell Q x y).mp
    rw [he]
    exact self_mem_cell Q y
  have hTwo : 2 ≤ (children Q B).card := by
    have hSub : {cell Q x,cell Q y} ⊆ children Q B := by
      intro C hC
      simp only [mem_insert,mem_singleton] at hC
      rcases hC with rfl|rfl
      · exact hx
      · exact hy
    have hc := card_le_card hSub
    simpa [hNe] using hc
  have hBud := children_budget P Q h hB
  omega

/-- Pointwise degree loss is controlled by local branching. No regularity
or graph symmetry is needed: only the external-degree bound on child cells. -/
theorem fiber_loss (P Q : Setoid V) (h : Refines Q P) (x : V)
    (T : Finset V) (l : ℕ)
    (hCap : ∀ C ∈ children Q (cell P x), C ≠ cell Q x →
      (T.filter fun v => v ∈ C).card ≤ l) :
    (T.filter fun v => v ∈ cell P x).card ≤
      (T.filter fun v => v ∈ cell Q x).card +
      ((blocks Q).card - (blocks P).card)*l := by
  classical
  let B := cell P x
  let D := cell Q x
  let Cs := children Q B
  have hD : D ∈ Cs := mem_filter.mpr ⟨cell_mem_blocks Q x,cell_subset P Q h x⟩
  have hEq : (T.filter fun v => v ∈ B).card =
      ∑ C ∈ Cs, (T.filter fun v => v ∈ C).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    by_cases hvB : v ∈ B
    · have hC : cell Q v ∈ Cs := by
        apply mem_filter.mpr
        refine ⟨cell_mem_blocks Q v,?_⟩
        change cell Q v ⊆ cell P x
        have he := cell_eq_of_rel P ((mem_cell P x v).mp hvB)
        rw [he]
        exact cell_subset P Q h v
      rw [sum_eq_single (cell Q v)]
      · simp [hvB,self_mem_cell]
      · intro C hC' hn
        have hBlock : C ∈ blocks Q := (mem_filter.mp hC').1
        have hn' : v ∉ C := fun hvC => hn ((mem_block_iff Q hBlock v).mp hvC)
        simp [hn']
      · exact fun hn => False.elim (hn hC)
    · have hz : ∀ C ∈ Cs, (if v ∈ C then 1 else 0 : ℕ) = 0 := by
        intro C hC
        have hs : C ⊆ B := (mem_filter.mp hC).2
        simp [show v ∉ C from fun hvC => hvB (hs hvC)]
      simp [hvB, sum_eq_zero hz]
  have hRest : (∑ C ∈ Cs.erase D, (T.filter fun v => v ∈ C).card) ≤
      (Cs.erase D).card*l := by
    calc
      _ ≤ ∑ _C ∈ Cs.erase D,l := by
        apply sum_le_sum
        intro C hC
        exact hCap C (mem_erase.mp hC).2 (mem_erase.mp hC).1
      _ = _ := by simp
  have hSplit := sum_erase_add (s := Cs) (f := fun C => (T.filter fun v => v ∈ C).card) hD
  have hSize := card_erase_add_one hD
  have hBudget := children_budget P Q h (cell_mem_blocks P x)
  have hCount : (Cs.erase D).card ≤ (blocks Q).card - (blocks P).card := by
    change (Cs.erase D).card ≤ _
    change Cs.card + (blocks P).card ≤ (blocks Q).card + 1 at hBudget
    omega
  have hMul := Nat.mul_le_mul_right l hCount
  change (T.filter fun v => v ∈ B).card ≤
      (T.filter fun v => v ∈ D).card + _
  omega

/-- Termination lemma: strict increases of a bounded natural measure
cannot continue forever. Works with any nonempty initial state. -/
theorem exists_terminal {X : Type*} (m : X → ℕ) (cap : ℕ)
    (hCap : ∀ x, m x ≤ cap) (terminal : X → Prop)
    (step : ∀ x, ¬ terminal x → ∃ y, m x < m y)
    (x : X) : ∃ y, terminal y := by
  classical
  have go : ∀ k : ℕ, ∀ z : X, cap - m z = k → ∃ y, terminal y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz
      by_cases ht : terminal z
      · exact ⟨z,ht⟩
      · obtain ⟨w,hw⟩ := step z ht
        have hLess : cap - m w < k := by
          have hz' := hCap z
          have hw' := hCap w
          omega
        exact ih (cap - m w) hLess w rfl
  exact go (cap - m x) x rfl

end DenseLovasz.Refinement
