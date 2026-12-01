/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.IslandStep

@[expose] public section

/-! Global fixed-budget structural argument over integer parameters. -/
namespace DenseLovasz.GlobalIslands
open Finset Islands Refinement IslandStep
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def IsAut (G : SimpleGraph V) (e : Equiv.Perm V) : Prop :=
  ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y

def Transitive (G : SimpleGraph V) : Prop :=
  ∀ x y : V, ∃ e : Equiv.Perm V, IsAut G e ∧ e x = y

def Invariant (G : SimpleGraph V) (P : Setoid V) : Prop :=
  ∀ e : Equiv.Perm V, IsAut G e →
    ∀ x y, P.r (e x) (e y) ↔ P.r x y

theorem inside_aut (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (e : Equiv.Perm V) (he : IsAut G e) :
    IsAut (inside G P) e := by
  intro x y
  change (G.Adj (e x) (e y) ∧ P.r (e x) (e y)) ↔
    (G.Adj x y ∧ P.r x y)
  exact and_congr (he x y) (hP e he x y)

theorem next_invariant (G : SimpleGraph V) (P : Setoid V) (l : ℕ)
    (hP : Invariant G P) : Invariant G (next G P l) := by
  intro e he x y
  change SameIsland (inside G P) l (e x) (e y) ↔
    SameIsland (inside G P) l x y
  exact sameIsland_map_iff (inside G P) l e (inside_aut G P hP e he) x y

theorem degree_aut (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : IsAut G e) (x : V) :
    vertexDegree G x = vertexDegree G (e x) := by
  classical
  unfold vertexDegree
  apply card_bij (fun y _ => e y)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (he x y).mpr (mem_filter.mp hy).2⟩
  · intro y _ z _ h
    exact e.injective h
  · intro z hz
    refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply z⟩
    exact (he x (e.symm z)).mp (by simpa using (mem_filter.mp hz).2)

theorem inside_regular (G : SimpleGraph V) (P : Setoid V)
    (hG : Transitive G) (hP : Invariant G P) (x y : V) :
    vertexDegree (inside G P) y = vertexDegree (inside G P) x := by
  obtain ⟨e,he,hxy⟩ := hG x y
  simpa [hxy] using (degree_aut (inside G P) e (inside_aut G P hP e he) x).symm

def indiscrete (V : Type u) : Setoid V where
  r := fun _ _ => True
  iseqv := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩

theorem indiscrete_invariant (G : SimpleGraph V) :
    Invariant G (indiscrete V) := by
  intro e he x y
  exact Iff.rfl

theorem indiscrete_cell (x : V) : cell (indiscrete V) x = univ := by
  classical
  ext y
  simp [mem_cell,indiscrete]

theorem indiscrete_blocks [Nonempty V] :
    (blocks (indiscrete V)).card = 1 := by
  classical
  have hEq : blocks (indiscrete V) = {(univ : Finset V)} := by
    ext C
    constructor
    · intro hC
      obtain ⟨x,hx⟩ := exists_cell_of_mem (indiscrete V) hC
      rw [indiscrete_cell] at hx
      simpa using hx.symm
    · intro hC
      have hC' : C = (univ : Finset V) := by simpa using hC
      obtain ⟨x⟩ := ‹Nonempty V›
      rw [hC',← indiscrete_cell x]
      exact cell_mem_blocks _ x
  rw [hEq,card_singleton]

theorem indiscrete_degree (G : SimpleGraph V) (x : V) :
    vertexDegree (inside G (indiscrete V)) x = vertexDegree G x := by
  classical
  have he : inside G (indiscrete V) = G := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    change (G.Adj a b ∧ True) ↔ G.Adj a b
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  rw [he]

/-- A partition is admissible if its number of blocks is bounded and each
    removed edge is paid by the global number of extra blocks. -/
structure Admissible (G : SimpleGraph V) (l R d0 : ℕ) where
  P : Setoid V
  invariant : Invariant G P
  count : (blocks P).card ≤ R
  budget : ∀ v, d0 ≤ vertexDegree (inside G P) v + ((blocks P).card-1)*l

theorem initial (G : SimpleGraph V) [Nonempty V] (l R d0 : ℕ)
    (hR : 1 ≤ R) (hDeg : ∀ x, d0 ≤ vertexDegree G x) :
    Nonempty (Admissible G l R d0) := by
  refine ⟨⟨indiscrete V,indiscrete_invariant G,?_,?_⟩⟩
  · rw [indiscrete_blocks]
    exact hR
  · intro x
    rw [indiscrete_blocks,indiscrete_degree]
    simpa using hDeg x

/-- Every new block has at least M vertices, by the local codegree bound.
The numerical hypotheses are intentionally integer-only; a separate
parameter lemma will obtain them from a positive real density. -/
theorem next_min_size (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G)
    (hReserve : D + (R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (s : Admissible G l R d0) (x : V) :
    M ≤ (cell (next G s.P l) x).card := by
  classical
  let H := inside G s.P
  let d := vertexDegree H x
  let n := Fintype.card V
  have hN : 0 < n := Fintype.card_pos
  have hLoss : ((blocks s.P).card-1)*l ≤ (R-1)*l :=
    Nat.mul_le_mul_right l (Nat.sub_le_sub_right s.count 1)
  have hBudget := s.budget x
  change d0 ≤ d + ((blocks s.P).card-1)*l at hBudget
  have hD : D ≤ d := by omega
  have hDD : D*D ≤ d*d := Nat.mul_le_mul hD hD
  have hReg : ∀ y, vertexDegree H y = d :=
    fun y => inside_regular G s.P hG s.invariant x y
  have hCodeg := island_codeg_bound H l d hReg x
  rw [← next_cell G s.P l] at hCodeg
  change d*d ≤ ((cell (next G s.P l) x).card+2*l)*n at hCodeg
  have hIneq : (M+2*l)*n ≤ ((cell (next G s.P l) x).card+2*l)*n :=
    hScale.trans (hDD.trans hCodeg)
  by_contra! h
  have hh := Nat.mul_le_mul_right n (show (cell (next G s.P l) x).card+2*l+1 ≤ M+2*l by omega)
  rw [Nat.add_mul] at hh
  omega

theorem next_count (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M)
    (s : Admissible G l R d0) :
    (blocks (next G s.P l)).card ≤ R := by
  classical
  let Q := next G s.P l
  have hLower : (blocks Q).card*M ≤ ∑ B ∈ blocks Q, B.card := by
    calc
      _ = ∑ _B ∈ blocks Q,M := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro B hB
        obtain ⟨x,hx⟩ := exists_cell_of_mem Q hB
        rw [← hx]
        exact next_min_size G l R d0 D M hG hReserve hScale s x
  rw [sum_block_card] at hLower
  change (blocks Q).card ≤ R
  by_contra! h
  have hh := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
  exact (not_le_of_gt hCap) (hh.trans hLower)

/-- One refinement stays inside the admissible state space. -/
noncomputable def advance (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M)
    (s : Admissible G l R d0) : Admissible G l R d0 where
  P := next G s.P l
  invariant := next_invariant G s.P l s.invariant
  count := next_count G l R d0 D M hG hReserve hScale hCap s
  budget := by
    intro x
    let r := (blocks s.P).card
    let r' := (blocks (next G s.P l)).card
    have hR : 0 < r := card_pos.mpr ⟨cell s.P x,cell_mem_blocks s.P x⟩
    have hC := children_budget s.P (next G s.P l) (next_refines G s.P l)
      (cell_mem_blocks s.P x)
    have hChild : 0 < (children (next G s.P l) (cell s.P x)).card :=
      card_pos.mpr (children_nonempty s.P _ (next_refines G s.P l) (cell_mem_blocks s.P x))
    change (children (next G s.P l) (cell s.P x)).card+r ≤ r'+1 at hC
    have hMon : r ≤ r' := by omega
    have hTel : (r'-r)+(r-1) = r'-1 := by omega
    have hLoss := next_degree_loss G s.P l x
    change vertexDegree (inside G s.P) x ≤ vertexDegree (inside G (next G s.P l)) x+(r'-r)*l at hLoss
    have hb := s.budget x
    change d0 ≤ vertexDegree (inside G s.P) x+(r-1)*l at hb
    have hMul := congrArg (fun t : ℕ => t*l) hTel
    rw [Nat.add_mul] at hMul
    change d0 ≤ vertexDegree (inside G (next G s.P l)) x+(r'-1)*l
    omega

/-- Stable means that no low cut of the restricted graph separates two
vertices of one old block. Restricting to any cell gives edge resilience. -/
def Stable (G : SimpleGraph V) (P : Setoid V) (l : ℕ) : Prop :=
  ∀ x y, P.r x y → (next G P l).r x y

/-- Finite fixed-budget invariant island decomposition: pure graph
conclusion given explicit integer numerical inequalities. This theorem
does not assume a structural partition or a CHM theorem as a premise. -/
theorem exists_stable (G : SimpleGraph V) (l R d0 D M : ℕ)
    [Nonempty V] (hG : Transitive G) (hR : 1 ≤ R)
    (hDeg : ∀ x, d0 ≤ vertexDegree G x)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M) :
    ∃ s : Admissible G l R d0, Stable G s.P l := by
  classical
  obtain ⟨s0⟩ := initial G l R d0 hR hDeg
  let measure : Admissible G l R d0 → ℕ := fun s => (blocks s.P).card
  apply exists_terminal measure R (fun s => s.count)
    (fun s => Stable G s.P l) ?_ s0
  intro s hs
  let s' := advance G l R d0 D M hG hReserve hScale hCap s
  refine ⟨s',?_⟩
  unfold Stable at hs
  push_neg at hs
  obtain ⟨x,y,hxy,hn⟩ := hs
  change (blocks s.P).card < (blocks (next G s.P l)).card
  exact next_strict G s.P l x y hxy hn

end DenseLovasz.GlobalIslands
