/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.CanonicalCut

@[expose] public section

/-! Finish the canonical near-bipartite branch and state the dichotomy
with explicit normalized parameters. -/
namespace DenseLovasz.BipartiteCore
open Finset Islands IronCut Incidence RobustTransfer GlobalIslands CanonicalCut
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def CutInvariant (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ e : Equiv.Perm V, IsAut G e → ∃ b : Bool, ∀ v, c v = relabel b (c (e v))

def crossing (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := G.irrefl h.1

theorem crossing_transitive (G : SimpleGraph V) (c : V → Bool)
    (hG : Transitive G) (hc : CutInvariant G c) :
    Transitive (crossing G c) := by
  intro x y
  obtain ⟨e,he,hxy⟩ := hG x y
  obtain ⟨b,hb⟩ := hc e he
  refine ⟨e,?_,hxy⟩
  intro v w
  change (G.Adj (e v) (e w) ∧ c (e v) ≠ c (e w)) ↔
    (G.Adj v w ∧ c v ≠ c w)
  have hNe : c v ≠ c w ↔ c (e v) ≠ c (e w) := by
    rw [hb v,hb w,relabel_ne_iff]
  exact and_congr (he v w) hNe.symm

theorem exists_other_label (G : SimpleGraph V) (c : V → Bool)
    (h : ∀ v, intDegree G c v < (vertexDegree G v : ℝ)) (v : V) :
    ∃ w : V, c v ≠ c w := by
  classical
  by_contra! hn
  have hAll : side c (c v) = univ := by
    ext w
    simp [side,hn w]
  have hh := h v
  unfold intDegree labelCount at hh
  rw [hAll] at hh
  change (vertexDegree G v : ℝ) < (vertexDegree G v : ℝ) at hh
  exact (lt_irrefl _) hh

theorem both_sides (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (h : ∀ v, intDegree G c v < (vertexDegree G v : ℝ)) :
    (side c false).Nonempty ∧ (side c true).Nonempty := by
  classical
  let v : V := Classical.choice ‹Nonempty V›
  obtain ⟨w,hw⟩ := exists_other_label G c h v
  cases hv : c v <;> cases hw' : c w
  · simp [hv,hw'] at hw
  · exact ⟨⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩,
      ⟨w,mem_filter.mpr ⟨mem_univ _,hw'⟩⟩⟩
  · exact ⟨⟨w,mem_filter.mpr ⟨mem_univ _,hw'⟩⟩,
      ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩⟩
  · simp [hv,hw'] at hw

/-- An automorphism sending a false-labeled vertex to a true-labeled
vertex must swap the labels globally, hence the sides have equal order. -/
theorem balanced (G : SimpleGraph V) (c : V → Bool)
    (hG : Transitive G) (hc : CutInvariant G c)
    (h0 : (side c false).Nonempty) (h1 : (side c true).Nonempty) :
    (side c false).card = (side c true).card := by
  classical
  obtain ⟨x,hx⟩ := h0
  obtain ⟨y,hy⟩ := h1
  obtain ⟨e,he,hxy⟩ := hG x y
  obtain ⟨b,hb⟩ := hc e he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hSwap : b = true := by
    cases b
    · have h := hb x
      rw [hxy,hx',hy'] at h
      simp [relabel] at h
    · rfl
  subst b
  apply card_bij (fun v _ => e v)
  · intro v hv
    have hh := hb v
    rw [(mem_filter.mp hv).2] at hh
    have hv' : c (e v) = true := by
      cases h : c (e v) <;> simp [relabel,h] at hh ⊢
    exact mem_filter.mpr ⟨mem_univ _,hv'⟩
  · intro v _ w _ h
    exact e.injective h
  · intro w hw
    have hh := hb (e.symm w)
    rw [e.apply_symm_apply,(mem_filter.mp hw).2] at hh
    have hw' : c (e.symm w) = false := by simpa [relabel] using hh
    exact ⟨e.symm w,mem_filter.mpr ⟨mem_univ _,hw'⟩,e.apply_symm_apply w⟩

theorem crossing_degree (G : SimpleGraph V) (c : V → Bool) (v : V) :
    (vertexDegree G v : ℝ) =
      (vertexDegree (crossing G c) v : ℝ) + intDegree G c v := by
  classical
  have hSplit := card_filter_add_card_filter_not
    (s := univ.filter (G.Adj v)) (fun w => c v ≠ c w)
  have hCross : (univ.filter (G.Adj v)).filter (fun w => c v ≠ c w) =
      univ.filter ((crossing G c).Adj v) := by
    apply Finset.ext
    intro w
    constructor
    · intro hw
      have h := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h.1).2,h.2⟩
    · intro hw
      have h : G.Adj v w ∧ c v ≠ c w := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,h.2⟩
  have hInt : (univ.filter (G.Adj v)).filter (fun w => ¬ c v ≠ c w) =
      (side c (c v)).filter (G.Adj v) := by
    ext w
    simp [side,eq_comm,and_comm]
  rw [hCross,hInt] at hSplit
  unfold vertexDegree intDegree labelCount localCount
  exact_mod_cast hSplit.symm

/-- Delete edges of maximum local degree at most L-a; an L-iron graph
remains a-iron. Here the deleted edges are exactly internal edges. -/
theorem crossing_iron (G : SimpleGraph V) (c : V → Bool) (L a : ℝ)
    (ha : a ≤ L) (hIron : IsIron G L)
    (hLoss : ∀ v, intDegree G c v ≤ L-a) :
    IsIron (crossing G c) a := by
  classical
  intro f U hU h0 h1
  obtain ⟨v,hv,hBig⟩ := hIron f U (hU.trans ha) h0 h1
  have hSub : survivingCross G f U v ⊆
      survivingCross (crossing G c) f U v ∪ (side c (c v)).filter (G.Adj v) := by
    intro w hw
    have hh := mem_filter.mp hw
    have hEdge := (mem_filter.mp hh.1).2
    by_cases hc : c v = c w
    · exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hc.symm⟩,hEdge.1⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,⟨hEdge.1,hc⟩,hEdge.2⟩,hh.2⟩))
  have hCard := card_le_card hSub
  have hUnion := card_union_le (survivingCross (crossing G c) f U v)
    ((side c (c v)).filter (G.Adj v))
  have hBoundNat := hCard.trans hUnion
  have hBound : ((survivingCross G f U v).card : ℝ) ≤
      ((survivingCross (crossing G c) f U v).card : ℝ) + intDegree G c v := by
    unfold intDegree labelCount localCount
    exact_mod_cast hBoundNat
  exact ⟨v,hv,by linarith only [hBound,hLoss v,hBig]⟩

/-- Either the graph itself is a robust expander or a canonical
balanced bipartite spanning subgraph retains linear degree and iron
connectivity. Only transitivity, density, and iron are hypotheses. -/
theorem dichotomy (G : SimpleGraph V) [Nonempty V]
    (hG : Transitive G) (k : ℝ) (hk : 0 < k) (hkSmall : k ≤ 1/4)
    (hD : ∀ v, k*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hIron : IsIron G (k*(Fintype.card V : ℝ))) :
    Robust G (k^3/32768) (k/1024) ∨
      ∃ c : V → Bool, CutInvariant G c ∧
        (side c false).Nonempty ∧ (side c true).Nonempty ∧
        (side c false).card = (side c true).card ∧
        Transitive (crossing G c) ∧
        (∀ v, (k/2)*(Fintype.card V : ℝ) ≤ (vertexDegree (crossing G c) v : ℝ)) ∧
        IsIron (crossing G c) ((k/2)*(Fintype.card V : ℝ)) := by
  classical
  let eta := k^2/128
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hk2 : k^2 ≤ k := by
    have h := mul_le_mul_of_nonneg_left (show k ≤ 1 by linarith) hk.le
    nlinarith only [h]
  have hk3 : k^3 ≤ k^2 := by
    have h := mul_le_mul_of_nonneg_left (show k ≤ 1 by linarith) (sq_nonneg k)
    nlinarith only [h]
  by_cases hFar : FarBipartite G eta
  · left
    let x : V := Classical.choice ‹Nonempty V›
    let d := vertexDegree G x
    have hReg : ∀ v, vertexDegree G v = d := by
      intro v
      obtain ⟨e,he,hev⟩ := hG v x
      simpa [d,hev] using degree_aut G e he v
    have hCut : 6*(k^3/32768) < k*(k^2/2048)/2 := by
      have hp : 0 < k^3 := by positivity
      nlinarith only [hp]
    have hPay : 4*(k^2/2048)+3*(k^3/32768) < eta := by
      dsimp [eta]
      have hp : 0 < k^2 := by positivity
      nlinarith only [hp,hk3]
    exact robust_of_iron_far G d hReg k eta (k^3/32768) (k/1024)
      (k^2/2048) hk (by positivity) (by positivity)
      (by linarith only [hk2,hk]) (by linarith only [hk2,hk])
      hCut hPay hIron hFar
  · right
    unfold FarBipartite at hFar
    push_neg at hFar
    obtain ⟨f,hf⟩ := hFar
    let t := k/16
    let c := repair G f
    have hMargin : 2*(eta+2*t) < k := by
      dsimp [eta,t]
      linarith only [hk2,hk]
    have hPay : 2*eta < k*t/2 := by
      dsimp [eta,t]
      have hp : 0 < k^2 := by positivity
      nlinarith only [hp]
    have ht : 0 < t := by dsimp [t]; positivity
    have htk : t ≤ k := by dsimp [t]; linarith
    have hMin := repair_minority G f hG k eta t hD
      (by linarith) hk ht htk hPay hIron hf.le
    have hInv : CutInvariant G c := repair_invariant G f hG k eta t hD
      hMargin hk ht htk hPay hIron hf.le
    have hBound := repair_internal_bound G f k eta t hD hk
      (by linarith) hMin hf.le
    have hDiv : 2*eta/k = k/64 := by
      dsimp [eta]
      field_simp [ne_of_gt hk] <;> ring
    have hSmall : eta+t+2*eta/k < k/2 := by
      rw [hDiv]
      dsimp [eta,t]
      linarith only [hk2,hk]
    have hLoss : ∀ v, intDegree G c v < (k/2)*n := by
      intro v
      exact (hBound v).trans_lt (mul_lt_mul_of_pos_right hSmall hn)
    have hStrict : ∀ v, intDegree G c v < (vertexDegree G v : ℝ) := by
      intro v
      have hd := hD v
      have h := hLoss v
      have hp := mul_pos hk hn
      nlinarith only [hd,h,hp]
    obtain ⟨h0,h1⟩ := both_sides G c hStrict
    refine ⟨c,hInv,h0,h1,balanced G c hG hInv h0 h1,
      crossing_transitive G c hG hInv,?_,?_⟩
    · intro v
      have hd := hD v
      have h := hLoss v
      have he := crossing_degree G c v
      change k*n ≤ (vertexDegree G v : ℝ) at hd
      linarith only [hd,h,he]
    · apply crossing_iron G c (k*n) ((k/2)*n)
      · have hp := mul_pos hk hn
        linarith
      · exact hIron
      · intro v
        have h := hLoss v
        linarith

end DenseLovasz.BipartiteCore
