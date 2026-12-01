/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-! Matching contraction on a finite bipartite relation.
The same-side endpoint surgery is deliberately absent; the circuit
pairings ensure opposite-side requests. -/
namespace DenseLovasz.MatchingContraction
open Finset
open scoped Classical
universe u v
variable {A : Type u} {B : Type v}
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

noncomputable def countTo (r : A → B → Prop) (S : Finset A) (b : B) : ℕ :=
  (S.filter fun a => r a b).card

noncomputable def countFrom (r : A → B → Prop) (T : Finset B) (a : A) : ℕ :=
  (T.filter (r a)).card

noncomputable def rn (r : A → B → Prop) (nu : ℝ) (S : Finset A) : Finset B :=
  univ.filter fun b => nu*(Fintype.card A : ℝ) ≤ (countTo r S b : ℝ)

def RelRobust (r : A → B → Prop) (nu tau : ℝ) : Prop :=
  ∀ S : Finset A, tau*(Fintype.card A : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(Fintype.card A : ℝ) →
    (S.card : ℝ)+nu*(Fintype.card A : ℝ) ≤ ((rn r nu S).card : ℝ)

noncomputable def nbrs (r : A → B → Prop) (S : Finset A) : Finset B :=
  univ.filter fun b => ∃ a ∈ S, r a b

/-- Hall's condition from expansion in the middle window and minimum
degree at both ends. Only A-to-B robust expansion is required. -/
theorem matching_of_robust (r : A → B → Prop) (nu tau alpha : ℝ)
    [Nonempty A] (hEq : Fintype.card A = Fintype.card B)
    (hNu : 0 < nu) (hTa : tau ≤ alpha)
    (hR : RelRobust r nu tau)
    (hA : ∀ a, alpha*(Fintype.card A : ℝ) ≤ (countFrom r univ a : ℝ))
    (hB : ∀ b, alpha*(Fintype.card A : ℝ) ≤ (countTo r univ b : ℝ)) :
    ∃ M : A ≃ B, ∀ a, r a (M a) := by
  classical
  let m : ℝ := Fintype.card A
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hall : ∀ S : Finset A, S.card ≤ (nbrs r S).card := by
    intro S
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    by_cases hSmall : (S.card : ℝ) < tau*m
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hEmpty
      have hs : univ.filter (r a) ⊆ nbrs r S := by
        intro b hb
        exact mem_filter.mpr ⟨mem_univ _,a,ha,(mem_filter.mp hb).2⟩
      have hCard := card_le_card hs
      change countFrom r univ a ≤ (nbrs r S).card at hCard
      have hh : (S.card : ℝ) ≤ (countFrom r univ a : ℝ) :=
        hSmall.le.trans ((mul_le_mul_of_nonneg_right hTa hm.le).trans (hA a))
      exact (by exact_mod_cast hh : S.card ≤ countFrom r univ a).trans hCard
    by_cases hLarge : (1-tau)*m < (S.card : ℝ)
    · have hAll : nbrs r S = univ := by
        apply eq_univ_of_forall
        intro b
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        by_contra hn
        have hSub : univ.filter (fun a => r a b) ⊆ Sᶜ := by
          intro a ha
          exact mem_compl.mpr (fun h => hn ⟨a,h,(mem_filter.mp ha).2⟩)
        have hCard : (countTo r univ b : ℝ) ≤ (Sᶜ.card : ℝ) := by
          exact_mod_cast card_le_card hSub
        have hComp : (Sᶜ.card : ℝ)+(S.card : ℝ) = m := by
          dsimp only [m]
          exact_mod_cast (show Sᶜ.card+S.card = Fintype.card A by
            rw [add_comm]; exact card_add_card_compl S)
        have hPay := mul_le_mul_of_nonneg_right hTa hm.le
        linarith only [hCard,hComp,hPay,hB b,hLarge]
      rw [hAll,card_univ,← hEq]
      exact card_le_univ S
    · have hRob := hR S (le_of_not_gt hSmall) (le_of_not_gt hLarge)
      have hSub : rn r nu S ⊆ nbrs r S := by
        intro b hb
        have hCount := (mem_filter.mp hb).2
        have hPos : 0 < (countTo r S b : ℝ) :=
          (mul_pos hNu hm).trans_le hCount
        have hNat : 0 < countTo r S b := by exact_mod_cast hPos
        obtain ⟨a,ha⟩ := card_pos.mp hNat
        have hMem := mem_filter.mp ha
        exact mem_filter.mpr ⟨mem_univ _,a,hMem.1,hMem.2⟩
      have hCard : ((rn r nu S).card : ℝ) ≤ ((nbrs r S).card : ℝ) :=
        by exact_mod_cast card_le_card hSub
      exact_mod_cast (show (S.card : ℝ) ≤ ((nbrs r S).card : ℝ) by
        linarith only [hRob,hCard,mul_pos hNu hm])
  obtain ⟨f,hf,hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hEq⟩),hr⟩

/-- Elementary local deletion bound, with no relation between the
cardinalities of the two types needed. -/
theorem filter_loss {X : Type*} [DecidableEq X] (S F : Finset X)
    (p q : X → Prop) (h : ∀ x, p x → x ∉ F → q x) :
    (S.filter p).card ≤ (S.filter q).card + F.card := by
  classical
  have hSub : S.filter p ⊆ S.filter q ∪ F := by
    intro x hx
    have hh := mem_filter.mp hx
    by_cases hxF : x ∈ F
    · exact mem_union.mpr (Or.inr hxF)
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hh.1,h x hh.2 hxF⟩))
  exact (card_le_card hSub).trans (card_union_le _ _)

def trim (r : A → B → Prop) (X : Finset A) (Y : Finset B) (a : A) (b : B) : Prop :=
  r a b ∧ ¬ (a ∈ X ∧ b ∈ Y)

theorem trim_to_loss (r : A → B → Prop) (X : Finset A) (Y : Finset B)
    (S : Finset A) (b : B) :
    countTo r S b ≤ countTo (trim r X Y) S b + X.card := by
  apply filter_loss S X (fun a => r a b) (fun a => trim r X Y a b)
  exact fun a ha hx => ⟨ha,fun h => hx h.1⟩

theorem trim_from_loss (r : A → B → Prop) (X : Finset A) (Y : Finset B)
    (T : Finset B) (a : A) :
    countFrom r T a ≤ countFrom (trim r X Y) T a + Y.card := by
  apply filter_loss T Y (r a) (trim r X Y a)
  exact fun b hb hy => ⟨hb,fun h => hy h.2⟩

theorem trim_robust (r : A → B → Prop) (X : Finset A) (Y : Finset B)
    (nu tau : ℝ) (hNu : 0 ≤ nu)
    (hBudget : (X.card : ℝ) ≤ nu*(Fintype.card A : ℝ)/2)
    (hR : RelRobust r nu tau) :
    RelRobust (trim r X Y) (nu/2) tau := by
  classical
  intro S hlo hhi
  have hSub : rn r nu S ⊆ rn (trim r X Y) (nu/2) S := by
    intro b hb
    have hc := (mem_filter.mp hb).2
    have hl : (countTo r S b : ℝ) ≤
        (countTo (trim r X Y) S b : ℝ)+(X.card : ℝ) :=
      by exact_mod_cast trim_to_loss r X Y S b
    exact mem_filter.mpr ⟨mem_univ _,by linarith only [hc,hl,hBudget]⟩
  have hCard : ((rn r nu S).card : ℝ) ≤ ((rn (trim r X Y) (nu/2) S).card : ℝ) :=
    by exact_mod_cast card_le_card hSub
  have h := hR S hlo hhi
  have hp := mul_nonneg hNu (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)
  linarith only [h,hCard,hp]

/-- The contracted digraph has an arc a→a' when a can go to M(a')
in the bipartite relation. A directed path lifts as
M(a₁),a₁,M(a₂),a₂,...,M(aₖ),aₖ. -/
def contract (r : A → B → Prop) (M : A ≃ B) : Digraph A where
  Adj x y := r x (M y) ∧ x ≠ y

noncomputable def inCount (D : Digraph A) (S : Finset A) (v : A) : ℕ :=
  (S.filter fun x => D.Adj x v).card

noncomputable def outCount (D : Digraph A) (v : A) : ℕ :=
  (univ.filter fun y => D.Adj v y).card

noncomputable def dirRN (D : Digraph A) (nu : ℝ) (S : Finset A) : Finset A :=
  univ.filter fun v => nu*(Fintype.card A : ℝ) ≤ (inCount D S v : ℝ)

def DirRobust (D : Digraph A) (nu tau : ℝ) : Prop :=
  ∀ S : Finset A, tau*(Fintype.card A : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(Fintype.card A : ℝ) →
    (S.card : ℝ)+nu*(Fintype.card A : ℝ) ≤ ((dirRN D nu S).card : ℝ)

theorem contract_in_loss (r : A → B → Prop) (M : A ≃ B)
    (S : Finset A) (v : A) :
    countTo r S (M v) ≤ inCount (contract r M) S v + 1 := by
  classical
  have h := filter_loss S {v} (fun x => r x (M v)) (fun x => (contract r M).Adj x v)
    (fun x hx hne => ⟨hx,by simpa using hne⟩)
  simpa only [countTo,inCount,card_singleton] using h

theorem contract_out_loss (r : A → B → Prop) (M : A ≃ B) (v : A) :
    countFrom r univ v ≤ outCount (contract r M) v + 1 := by
  classical
  have he : (univ.filter (r v)).card = (univ.filter fun x => r v (M x)).card := by
    symm
    apply card_bij (fun x _ => M x)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact M.injective h
    · intro y hy
      exact ⟨M.symm y,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hy).2⟩,M.apply_symm_apply y⟩
  have h := filter_loss (univ : Finset A) {v} (fun x => r v (M x))
    (fun x => (contract r M).Adj v x) (fun x hx hn => ⟨hx,by
      have h' : x ≠ v := by simpa using hn
      exact h'.symm⟩)
  unfold countFrom outCount
  rw [he]
  simpa only [card_singleton] using h

/-- The perfect matching is chosen in the trimmed graph, but the
contracted arcs may use the full original graph: only the matching
itself must avoid start-end edges. Thus robustness loses just ONE
neighbor, not all of the terminal deletions. -/
theorem contract_robust (r : A → B → Prop) (M : A ≃ B)
    (nu tau : ℝ) (hNu : 0 ≤ nu)
    (hBudget : 1 ≤ nu*(Fintype.card A : ℝ)/2)
    (hR : RelRobust r nu tau) :
    DirRobust (contract r M) (nu/2) tau := by
  classical
  intro S hlo hhi
  let T := rn r nu S
  have hSub : T.map M.symm.toEmbedding ⊆ dirRN (contract r M) (nu/2) S := by
    intro v hv
    obtain ⟨b,hb,hbv⟩ := mem_map.mp hv
    have he : M.symm b = v := hbv
    have hMb : M v = b := by rw [← he,M.apply_symm_apply]
    have hCount := (mem_filter.mp hb).2
    have hl : (countTo r S (M v) : ℝ) ≤ (inCount (contract r M) S v : ℝ)+1 :=
      by exact_mod_cast contract_in_loss r M S v
    rw [hMb] at hl
    exact mem_filter.mpr ⟨mem_univ _,by linarith only [hCount,hl,hBudget]⟩
  have hc := card_le_card hSub
  rw [card_map] at hc
  have hCard : (T.card : ℝ) ≤ ((dirRN (contract r M) (nu/2) S).card : ℝ) :=
    by exact_mod_cast hc
  have hGrow := hR S hlo hhi
  have hp := mul_nonneg hNu (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)
  linarith only [hCard,hGrow,hp]

/-- A matching avoiding every edge between terminal sets, plus a
robust contracted digraph of linear semidegree. The returned matching
uses original edges. No Hamiltonicity/linkage theorem is a premise. -/
theorem exists_contraction (r : A → B → Prop) [Nonempty A]
    (X : Finset A) (Y : Finset B) (nu tau alpha : ℝ)
    (hEq : Fintype.card A = Fintype.card B)
    (hNu : 0 < nu) (hTau : tau ≤ alpha/2)
    (hR : RelRobust r nu tau)
    (hA : ∀ a, alpha*(Fintype.card A : ℝ) ≤ (countFrom r univ a : ℝ))
    (hB : ∀ b, alpha*(Fintype.card A : ℝ) ≤ (countTo r univ b : ℝ))
    (hX : (X.card : ℝ) ≤ nu*(Fintype.card A : ℝ)/2)
    (hXA : (X.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2)
    (hYA : (Y.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2)
    (hOneN : 1 ≤ nu*(Fintype.card A : ℝ)/2)
    (hOneA : 1 ≤ alpha*(Fintype.card A : ℝ)/2) :
    ∃ M : A ≃ B, (∀ a, r a (M a)) ∧
      (∀ a ∈ X, M a ∉ Y) ∧ DirRobust (contract r M) (nu/2) tau ∧
      (∀ a, (alpha/2)*(Fintype.card A : ℝ) ≤ (inCount (contract r M) univ a : ℝ)) ∧
      (∀ a, (alpha/2)*(Fintype.card A : ℝ) ≤ (outCount (contract r M) a : ℝ)) := by
  classical
  let q := trim r X Y
  have hRA : ∀ a, (alpha/2)*(Fintype.card A : ℝ) ≤ (countFrom q univ a : ℝ) := by
    intro a
    have hl : (countFrom r univ a : ℝ) ≤ (countFrom q univ a : ℝ)+(Y.card : ℝ) :=
      by exact_mod_cast trim_from_loss r X Y univ a
    linarith only [hl,hA a,hYA]
  have hRB : ∀ b, (alpha/2)*(Fintype.card A : ℝ) ≤ (countTo q univ b : ℝ) := by
    intro b
    have hl : (countTo r univ b : ℝ) ≤ (countTo q univ b : ℝ)+(X.card : ℝ) :=
      by exact_mod_cast trim_to_loss r X Y univ b
    linarith only [hl,hB b,hXA]
  obtain ⟨M,hM⟩ := matching_of_robust q (nu/2) tau (alpha/2) hEq
    (by positivity) hTau (trim_robust r X Y nu tau hNu.le hX hR) hRA hRB
  refine ⟨M,fun a => (hM a).1,fun a ha hb => (hM a).2 ⟨ha,hb⟩,
    contract_robust r M nu tau hNu.le hOneN hR,?_,?_⟩
  · intro a
    have hl : (countTo r univ (M a) : ℝ) ≤ (inCount (contract r M) univ a : ℝ)+1 :=
      by exact_mod_cast contract_in_loss r M univ a
    linarith only [hl,hB (M a),hOneA]
  · intro a
    have hl : (countFrom r univ a : ℝ) ≤ (outCount (contract r M) a : ℝ)+1 :=
      by exact_mod_cast contract_out_loss r M a
    linarith only [hl,hA a,hOneA]

end DenseLovasz.MatchingContraction
