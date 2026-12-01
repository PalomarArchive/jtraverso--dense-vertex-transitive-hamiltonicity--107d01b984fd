/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.IronUpgrade

@[expose] public section

/-! The stable invariant partition actually gives transitive
edge-resilient induced graphs on each cell. -/
namespace DenseLovasz.CellBridge
open Finset Islands Refinement IslandStep GlobalIslands IronUpgrade IronCut
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def cellGraph (G : SimpleGraph V) (P : Setoid V) (x : V) :
    SimpleGraph (cell P x) where
  Adj v w := G.Adj v.val w.val
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := G.irrefl h

theorem cell_relation (P : Setoid V) (x : V) (a b : cell P x) :
    P.r a.val b.val :=
  P.iseqv.trans (P.iseqv.symm ((mem_cell P x a.val).mp a.property))
    ((mem_cell P x b.val).mp b.property)

theorem automorphism_preserves_cell (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (x : V) (e : Equiv.Perm V) (he : IsAut G e)
    (a : cell P x) (ha : e a.val ∈ cell P x) (v : V) :
    v ∈ cell P x ↔ e v ∈ cell P x := by
  have hxa := (mem_cell P x a.val).mp a.property
  have hxea := (mem_cell P x (e a.val)).mp ha
  simp only [mem_cell]
  constructor
  · intro hxv
    have hav := P.iseqv.trans (P.iseqv.symm hxa) hxv
    exact P.iseqv.trans hxea ((hP e he a.val v).mpr hav)
  · intro hxev
    have heav := P.iseqv.trans (P.iseqv.symm hxea) hxev
    exact P.iseqv.trans hxa ((hP e he a.val v).mp heav)

noncomputable def restrictPerm (P : Setoid V) (x : V) (e : Equiv.Perm V)
    (h : ∀ v, v ∈ cell P x ↔ e v ∈ cell P x) :
    Equiv.Perm (cell P x) where
  toFun v := ⟨e v.val,(h v.val).mp v.property⟩
  invFun v := ⟨e.symm v.val,(h (e.symm v.val)).mpr (by simpa using v.property)⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)

/-- The stabilizer of a cell acts transitively on the cell. -/
theorem cell_transitive (G : SimpleGraph V) (P : Setoid V)
    (hP : Invariant G P) (hG : Transitive G) (x : V) :
    Transitive (cellGraph G P x) := by
  classical
  intro a b
  obtain ⟨e,he,hab⟩ := hG a.val b.val
  have ha : e a.val ∈ cell P x := by rw [hab]; exact b.property
  let f := restrictPerm P x e (automorphism_preserves_cell G P hP x e he a ha)
  refine ⟨f,?_,?_⟩
  · intro v w
    exact he v.val w.val
  · exact Subtype.ext hab

/-- Local degree is exactly the degree in the globally restricted graph. -/
theorem cell_degree (G : SimpleGraph V) (P : Setoid V) (x : V)
    (a : cell P x) :
    vertexDegree (cellGraph G P x) a = vertexDegree (inside G P) a.val := by
  classical
  unfold vertexDegree
  apply card_bij (fun w _ => w.val)
  · intro w hw
    have hadj := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,hadj,cell_relation P x a w⟩
  · intro v _ w _ h
    exact Subtype.ext h
  · intro w hw
    have hh := (mem_filter.mp hw).2
    have hw' : w ∈ cell P x := (mem_cell P x w).mpr
      (P.iseqv.trans ((mem_cell P x a.val).mp a.property) hh.2)
    exact ⟨⟨w,hw'⟩,mem_filter.mpr ⟨mem_univ _,hh.1⟩,rfl⟩

noncomputable def extendCut (P : Setoid V) (x : V)
    (c : cell P x → Bool) (v : V) : Bool :=
  if h : v ∈ cell P x then c ⟨v,h⟩ else false

theorem extendCut_inside (P : Setoid V) (x : V) (c : cell P x → Bool)
    (a : cell P x) : extendCut P x c a.val = c a := by
  simp [extendCut,a.property]

theorem extendCut_outside (P : Setoid V) (x : V) (c : cell P x → Bool)
    {v : V} (hv : v ∉ cell P x) : extendCut P x c v = false := by
  simp [extendCut,hv]

theorem cross_extend_inside (G : SimpleGraph V) (P : Setoid V) (x : V)
    (c : cell P x → Bool) (a : cell P x) :
    crossDegree (cellGraph G P x) c a =
      crossDegree (inside G P) (extendCut P x c) a.val := by
  classical
  unfold crossDegree crossSet
  apply card_bij (fun w _ => w.val)
  · intro w hw
    have hh := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,⟨hh.1,cell_relation P x a w⟩,?_⟩
    rw [extendCut_inside,extendCut_inside]
    exact hh.2
  · intro v _ w _ h
    exact Subtype.ext h
  · intro w hw
    have hh := (mem_filter.mp hw).2
    have hw' : w ∈ cell P x := (mem_cell P x w).mpr
      (P.iseqv.trans ((mem_cell P x a.val).mp a.property) hh.1.2)
    let b : cell P x := ⟨w,hw'⟩
    refine ⟨b,mem_filter.mpr ⟨mem_univ _,hh.1.1,?_⟩,rfl⟩
    have hNe := hh.2
    change extendCut P x c a.val ≠ extendCut P x c b.val at hNe
    rw [extendCut_inside,extendCut_inside] at hNe
    exact hNe

theorem cross_extend_outside (G : SimpleGraph V) (P : Setoid V) (x : V)
    (c : cell P x → Bool) {v : V} (hv : v ∉ cell P x) :
    crossDegree (inside G P) (extendCut P x c) v = 0 := by
  classical
  have hEmpty : crossSet (inside G P) (extendCut P x c) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh := (mem_filter.mp hw).2
    have hw' : w ∉ cell P x := by
      intro hwIn
      apply hv
      apply (mem_cell P x v).mpr
      exact P.iseqv.trans ((mem_cell P x w).mp hwIn) (P.iseqv.symm hh.1.2)
    exact hh.2 (by rw [extendCut_outside P x c hv,extendCut_outside P x c hw'])
  simp [crossDegree,hEmpty]

/-- A local low cut extends to a global low cut, contradicting stability
if it separates any two vertices of the cell. -/
theorem cell_edge_resilient (G : SimpleGraph V) (P : Setoid V) (l : ℕ)
    (hStable : Stable G P l) (x : V) :
    EdgeResilient (cellGraph G P x) l := by
  classical
  intro c hc a b
  let C := extendCut P x c
  have hLow : LowCut (inside G P) l C := by
    intro v
    by_cases hv : v ∈ cell P x
    · let w : cell P x := ⟨v,hv⟩
      have he := cross_extend_inside G P x c w
      change crossDegree (inside G P) C w.val ≤ l
      rw [← he]
      exact hc w
    · change crossDegree (inside G P) (extendCut P x c) v ≤ l
      rw [cross_extend_outside G P x c hv]
      exact Nat.zero_le _
  have hSame := hStable a.val b.val (cell_relation P x a b)
  change SameIsland (inside G P) l a.val b.val at hSame
  have he := hSame C hLow
  change extendCut P x c a.val = extendCut P x c b.val at he
  simpa only [extendCut_inside] using he

/-- The integer structural theorem: an invariant iron partition.
There is no structural input hypothesis besides vertex transitivity
and the original degree bound; all others are scalar inequalities. -/
theorem exists_iron_partition (G : SimpleGraph V) [Nonempty V]
    (l R d0 D M q b K : ℕ)
    (hG : Transitive G) (hR : 1 ≤ R)
    (hDeg : ∀ v, d0 ≤ vertexDegree G v)
    (hReserve : D+(R-1)*l ≤ d0)
    (hScale : (M+2*l)*Fintype.card V ≤ D*D)
    (hCap : Fintype.card V < (R+1)*M)
    (hGap : q+l ≤ D)
    (hSize : Fintype.card V < (K+1)*q)
    (hBudget : 2^(K+1)*(2*b) ≤ l) :
    ∃ s : Admissible G l R d0, Stable G s.P l ∧
      ∀ x : V,
        Transitive (cellGraph G s.P x) ∧
        (∀ v, D ≤ vertexDegree (cellGraph G s.P x) v) ∧
        IsIron (cellGraph G s.P x) (b : ℝ) := by
  classical
  obtain ⟨s,hs⟩ := exists_stable G l R d0 D M hG hR hDeg hReserve hScale hCap
  refine ⟨s,hs,?_⟩
  intro x
  have hTr := cell_transitive G s.P s.invariant hG x
  have hD : ∀ v, D ≤ vertexDegree (cellGraph G s.P x) v := by
    intro v
    rw [cell_degree]
    have hLoss : ((blocks s.P).card-1)*l ≤ (R-1)*l :=
      Nat.mul_le_mul_right l (Nat.sub_le_sub_right s.count 1)
    have hb := s.budget v.val
    omega
  have hLocal : Fintype.card (cell s.P x) < (K+1)*q := by
    rw [Fintype.card_coe]
    exact (card_le_univ (cell s.P x)).trans_lt hSize
  exact ⟨hTr,hD,iron_of_edge_resilient (cellGraph G s.P x)
    hTr D q l b K hD hGap hLocal hBudget (cell_edge_resilient G s.P l hs x)⟩

end DenseLovasz.CellBridge
