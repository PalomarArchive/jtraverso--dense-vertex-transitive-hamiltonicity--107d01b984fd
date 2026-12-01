/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-! Local finite-graph infrastructure for the fixed-budget island proof. -/

namespace DenseLovasz.Islands

open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbors of a vertex on the opposite side of a Boolean cut. -/
noncomputable def crossSet (G : SimpleGraph V) (c : V → Bool) (v : V) : Finset V :=
  univ.filter fun w => G.Adj v w ∧ c v ≠ c w

noncomputable def crossDegree (G : SimpleGraph V) (c : V → Bool) (v : V) : ℕ :=
  (crossSet G c v).card

def LowCut (G : SimpleGraph V) (l : ℕ) (c : V → Bool) : Prop :=
  ∀ v, crossDegree G c v ≤ l

/-- Intersection of the equivalence relations defined by all low cuts. -/
def SameIsland (G : SimpleGraph V) (l : ℕ) (x y : V) : Prop :=
  ∀ c : V → Bool, LowCut G l c → c x = c y

theorem sameIsland_refl (G : SimpleGraph V) (l : ℕ) (x : V) :
    SameIsland G l x x := fun _ _ => rfl

theorem sameIsland_symm (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : SameIsland G l x y) : SameIsland G l y x :=
  fun c hc => (h c hc).symm

theorem sameIsland_trans (G : SimpleGraph V) (l : ℕ) {x y z : V}
    (hxy : SameIsland G l x y) (hyz : SameIsland G l y z) :
    SameIsland G l x z :=
  fun c hc => (hxy c hc).trans (hyz c hc)

/-- Canonical, without choosing a decomposition or a maximal collection of cuts. -/
def islandSetoid (G : SimpleGraph V) (l : ℕ) : Setoid V where
  r := SameIsland G l
  iseqv := ⟨sameIsland_refl G l, sameIsland_symm G l, sameIsland_trans G l⟩

noncomputable def island (G : SimpleGraph V) (l : ℕ) (x : V) : Finset V :=
  univ.filter fun y => SameIsland G l x y

theorem mem_island (G : SimpleGraph V) (l : ℕ) (x y : V) :
    y ∈ island G l x ↔ SameIsland G l x y := by
  simp [island]

theorem self_mem_island (G : SimpleGraph V) (l : ℕ) (x : V) :
    x ∈ island G l x :=
  (mem_island G l x x).mpr (sameIsland_refl G l x)

theorem island_eq_of_same (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : SameIsland G l x y) : island G l x = island G l y := by
  ext z
  simp only [mem_island]
  constructor
  · exact fun hx => sameIsland_trans G l (sameIsland_symm G l h) hx
  · exact fun hy => sameIsland_trans G l h hy

theorem different_islands_disjoint (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : ¬ SameIsland G l x y) : Disjoint (island G l x) (island G l y) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  exact h (sameIsland_trans G l ((mem_island G l x z).mp hx)
    (sameIsland_symm G l ((mem_island G l y z).mp hy)))

theorem separating_cut (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : ¬ SameIsland G l x y) :
    ∃ c : V → Bool, LowCut G l c ∧ c x ≠ c y := by
  classical
  by_contra hNone
  apply h
  intro c hc
  by_contra hSep
  exact hNone ⟨c, hc, hSep⟩

/-- Pulling a cut back along a graph automorphism preserves its local budgets. -/
theorem crossDegree_pullback (G : SimpleGraph V) (e : Equiv.Perm V)
    (hAdj : ∀ a b, G.Adj (e a) (e b) ↔ G.Adj a b)
    (c : V → Bool) (v : V) :
    crossDegree G (fun w => c (e w)) v = crossDegree G c (e v) := by
  classical
  unfold crossDegree crossSet
  apply card_bij (fun w _ => e w)
  · intro w hw
    obtain ⟨_, hw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, (hAdj v w).mpr hw.1, hw.2⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro z hz
    obtain ⟨_, hz⟩ := mem_filter.mp hz
    refine ⟨e.symm z, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, e.apply_symm_apply z⟩
    · exact (hAdj v (e.symm z)).mp (by simpa using hz.1)
    · simpa using hz.2

theorem sameIsland_map (G : SimpleGraph V) (l : ℕ) (e : Equiv.Perm V)
    (hAdj : ∀ a b, G.Adj (e a) (e b) ↔ G.Adj a b)
    {x y : V} (h : SameIsland G l x y) : SameIsland G l (e x) (e y) := by
  intro c hc
  apply h (fun w => c (e w))
  intro v
  rw [crossDegree_pullback G e hAdj]
  exact hc (e v)

theorem sameIsland_map_iff (G : SimpleGraph V) (l : ℕ) (e : Equiv.Perm V)
    (hAdj : ∀ a b, G.Adj (e a) (e b) ↔ G.Adj a b)
    (x y : V) : SameIsland G l (e x) (e y) ↔ SameIsland G l x y := by
  constructor
  · intro h
    have hInv (a b : V) : G.Adj (e.symm a) (e.symm b) ↔ G.Adj a b := by
      simpa using (hAdj (e.symm a) (e.symm b)).symm
    simpa using sameIsland_map G l e.symm hInv h
  · exact sameIsland_map G l e hAdj

/-- A vertex external to an island has at most l neighbors in it. -/
theorem external_degree_le (G : SimpleGraph V) (l : ℕ) (x y : V)
    (h : y ∉ island G l x) :
    ((island G l x).filter (G.Adj y)).card ≤ l := by
  classical
  have hSep : ¬ SameIsland G l x y := fun hxy => h ((mem_island G l x y).mpr hxy)
  obtain ⟨c, hc, hxy⟩ := separating_cut G l hSep
  apply (card_le_card (s := (island G l x).filter (G.Adj y))
    (t := crossSet G c y) ?_).trans (hc y)
  intro z hz
  obtain ⟨hzI, hzAdj⟩ := mem_filter.mp hz
  have heq : c x = c z := (mem_island G l x z).mp hzI c hc
  exact mem_filter.mpr ⟨mem_univ _, hzAdj, fun hyz => hxy (heq.trans hyz.symm)⟩

/-- Number of common neighbors, written as the number of two-edge walks. -/
noncomputable def codeg (G : SimpleGraph V) (x y : V) : ℕ :=
  (univ.filter fun z => G.Adj x z ∧ G.Adj z y).card

noncomputable def vertexDegree (G : SimpleGraph V) (x : V) : ℕ :=
  (univ.filter (G.Adj x)).card

theorem codeg_le_card (G : SimpleGraph V) (x y : V) :
    codeg G x y ≤ Fintype.card V := by
  unfold codeg
  exact card_le_univ _

/-- Opposite sides of a low cut cannot share more than 2l neighbors. -/
theorem codeg_le_of_cut (G : SimpleGraph V) (l : ℕ) (c : V → Bool)
    (hc : LowCut G l c) {x y : V} (hxy : c x ≠ c y) :
    codeg G x y ≤ 2*l := by
  classical
  have hSub : (univ.filter fun z => G.Adj x z ∧ G.Adj z y) ⊆
      crossSet G c x ∪ crossSet G c y := by
    intro z hz
    have ha := (mem_filter.mp hz).2
    apply mem_union.mpr
    by_cases h : c x = c z
    · right
      exact mem_filter.mpr ⟨mem_univ _, ha.2.symm,
        fun hy => hxy (h.trans hy.symm)⟩
    · left
      exact mem_filter.mpr ⟨mem_univ _, ha.1, h⟩
  have hCard := card_le_card hSub
  have hUnion := card_union_le (crossSet G c x) (crossSet G c y)
  have hx := hc x
  have hy := hc y
  unfold crossDegree at hx hy
  unfold codeg
  omega

theorem codeg_le_of_different (G : SimpleGraph V) (l : ℕ) {x y : V}
    (h : ¬ SameIsland G l x y) : codeg G x y ≤ 2*l := by
  obtain ⟨c, hc, hxy⟩ := separating_cut G l h
  exact codeg_le_of_cut G l c hc hxy

/-- A regular graph has exactly d^2 ordered two-edge walks from x. -/
theorem sum_codeg_regular (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ v, vertexDegree G v = d) (x : V) :
    (∑ y : V, codeg G x y) = d*d := by
  classical
  simp only [codeg, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ z : V, (if G.Adj x z then d else 0) := by
      apply sum_congr rfl
      intro z _
      by_cases hz : G.Adj x z
      · simp only [hz, true_and, if_true]
        simpa only [vertexDegree, card_filter] using hreg z
      · simp [hz]
    _ = ∑ z : V, (if G.Adj x z then 1 else 0) * d := by
      apply sum_congr rfl
      intro z _
      by_cases hz : G.Adj x z <;> simp [hz]
    _ = d*d := by
      rw [← sum_mul, ← card_filter]
      exact congrArg (fun a : ℕ => a*d) (hreg x)

/-- The local cardinal bound driving termination of the global refinement.
    Its global real-parameter consequence is |I| >= alpha^2*n/8. -/
theorem island_codeg_bound (G : SimpleGraph V) (l d : ℕ)
    (hreg : ∀ v, vertexDegree G v = d) (x : V) :
    d*d ≤ ((island G l x).card + 2*l)*Fintype.card V := by
  classical
  let I := island G l x
  let n := Fintype.card V
  have hi : (∑ y ∈ I, codeg G x y) ≤ I.card*n := by
    calc
      _ ≤ ∑ _y ∈ I, n := sum_le_sum (fun y _ => codeg_le_card G x y)
      _ = _ := by simp
  have ho : (∑ y ∈ Iᶜ, codeg G x y) ≤ Iᶜ.card*(2*l) := by
    calc
      _ ≤ ∑ _y ∈ Iᶜ, 2*l := by
        apply sum_le_sum
        intro y hy
        apply codeg_le_of_different G l
        intro hxy
        exact (mem_compl.mp hy) ((mem_island G l x y).mpr hxy)
      _ = _ := by simp
  have hcomp : Iᶜ.card ≤ n := card_le_univ _
  have hmul := Nat.mul_le_mul_right (2*l) hcomp
  calc
    d*d = ∑ y : V, codeg G x y := (sum_codeg_regular G d hreg x).symm
    _ = (∑ y ∈ I, codeg G x y) + ∑ y ∈ Iᶜ, codeg G x y :=
      (sum_add_sum_compl (f := codeg G x) I).symm
    _ ≤ I.card*n + Iᶜ.card*(2*l) := Nat.add_le_add hi ho
    _ ≤ I.card*n + n*(2*l) := Nat.add_le_add_left hmul _
    _ = _ := by dsimp only [I, n]; ring

end DenseLovasz.Islands
