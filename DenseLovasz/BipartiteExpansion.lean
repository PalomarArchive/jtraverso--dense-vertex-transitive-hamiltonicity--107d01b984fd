/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.BipartiteCore

@[expose] public section

/-! Bipartite robust expansion from the same iron-cut bound, without
exceptional vertices. -/
namespace DenseLovasz.BipartiteExpansion
open Finset Islands IronCut Incidence RobustTransfer GlobalIslands BipartiteCore
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Bipartite (H : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ x y, H.Adj x y → c x ≠ c y

theorem side_compl (c : V → Bool) (i : Bool) :
    (side c i)ᶜ = side c (!i) := by
  ext v
  cases i <;> cases hv : c v <;> simp [side,hv]

theorem side_disjoint (c : V → Bool) (i : Bool) :
    Disjoint (side c i) (side c (!i)) := by
  rw [← side_compl]
  exact disjoint_compl_right

theorem mass_same_side_zero (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool) (S T : Finset V)
    (hS : S ⊆ side c i) (hT : T ⊆ side c i) :
    mass H S T = 0 := by
  rw [mass_eq_sum]
  apply sum_eq_zero
  intro v hv
  have hEmpty : T.filter (H.Adj v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh := mem_filter.mp hw
    exact hB v w hh.2
      (((mem_filter.mp (hS hv)).2).trans ((mem_filter.mp (hT hh.1)).2).symm)
  simp [localCount,hEmpty]

/-- Splitting the target side into a set and its difference gives
an exact partition of incidences. -/
theorem mass_sdiff (H : SimpleGraph V) (S B R : Finset V) (hR : R ⊆ B) :
    mass H S R + mass H S (B \ R) = mass H S B := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ R <;> by_cases hb : y ∈ B
  all_goals try simp [rect,hx,hy,hb]
  all_goals exact False.elim (hb (hR hy))

theorem mass_opposite (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool) (S : Finset V) (hS : S ⊆ side c i) :
    mass H S (side c (!i)) = mass H S univ := by
  have h := mass_compl H S (side c i)
  rw [mass_same_side_zero H c hB i S (side c i) hS (subset_refl _),
    zero_add,side_compl] at h
  exact h

/-- Only the two rectangles between opposite sides can cross S∪R. -/
theorem bip_cut (H : SimpleGraph V) (c : V → Bool) (hB : Bipartite H c)
    (i : Bool) (S R : Finset V)
    (hS : S ⊆ side c i) (hR : R ⊆ side c (!i)) :
    mass H (S ∪ R) (S ∪ R)ᶜ =
      mass H S (side c (!i) \ R) + mass H R (side c i \ S) := by
  classical
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have hxS : x ∈ S → c x = i := fun h => (mem_filter.mp (hS h)).2
  have hxR : x ∈ R → c x = !i := fun h => (mem_filter.mp (hR h)).2
  have hyS : y ∈ S → c y = i := fun h => (mem_filter.mp (hS h)).2
  have hyR : y ∈ R → c y = !i := fun h => (mem_filter.mp (hR h)).2
  by_cases hAdj : H.Adj x y
  · have hn := hB x y hAdj
    cases i <;> cases cx : c x <;> cases cy : c y <;>
      by_cases xs : x ∈ S <;> by_cases xr : x ∈ R <;>
      by_cases ys : y ∈ S <;> by_cases yr : y ∈ R <;>
      simp_all [rect,bit,side]
  · simp [rect,bit,hAdj]

noncomputable def bipRN (H : SimpleGraph V) (B S : Finset V) (a : ℝ) : Finset V :=
  B.filter fun v => a*(B.card : ℝ) ≤ localCount H S v

def BipRobust (H : SimpleGraph V) (A B : Finset V) (nu tau : ℝ) : Prop :=
  ∀ S : Finset V, S ⊆ A → tau*(A.card : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(A.card : ℝ) →
    (S.card : ℝ)+nu*(A.card : ℝ) ≤ ((bipRN H B S nu).card : ℝ)

/-- The bipartite branch is robust from either side, normalized by the
common SIDE order m, not the full order 2m. -/
theorem bip_robust_of_iron (H : SimpleGraph V) (c : V → Bool)
    (hB : Bipartite H c) (i : Bool)
    (hEq : (side c i).card = (side c (!i)).card)
    (hPos : (side c i).Nonempty) (d : ℕ)
    (hReg : ∀ v, vertexDegree H v = d)
    (kappa nu tau : ℝ) (hk : 0 < kappa) (hv : 0 < nu)
    (ht : 0 < tau) (htk : tau ≤ kappa) (hPay : 6*nu < kappa*tau/2)
    (hIron : IsIron H (kappa*((side c i).card : ℝ))) :
    BipRobust H (side c i) (side c (!i)) nu tau := by
  classical
  let A := side c i
  let B := side c (!i)
  let m : ℝ := A.card
  have hBcard : (B.card : ℝ) = m := by
    change ((side c (!i)).card : ℝ) = ((side c i).card : ℝ)
    exact_mod_cast hEq.symm
  have hm : 0 < m := by
    change (0 : ℝ) < ((side c i).card : ℝ)
    exact_mod_cast card_pos.mpr hPos
  have hAB : Aᶜ = B := side_compl c i
  have hBA : Bᶜ = A := by rw [← hAB,compl_compl]
  intro S hS hlo hhi
  by_contra! hFail
  let R := bipRN H B S nu
  have hR : R ⊆ B := filter_subset _ _
  have hD : (d : ℝ) ≤ m := by
    obtain ⟨x,hx⟩ := hPos
    have hSub : (univ.filter (H.Adj x)) ⊆ B := by
      intro y hy
      have hNe := hB x y (mem_filter.mp hy).2
      have hxi := (mem_filter.mp hx).2
      have hyi : c y = !i := by
        cases i <;> cases hc : c y <;> simp_all
      exact mem_filter.mpr ⟨mem_univ _,hyi⟩
    have hCard : (d : ℝ) ≤ (B.card : ℝ) := by
      rw [← hReg x]
      exact_mod_cast card_le_card hSub
    linarith only [hCard,hBcard]
  have hBad : mass H S (B \ R) ≤ nu*m^2 := by
    rw [mass_comm H S (B \ R),mass_eq_sum]
    calc
      _ ≤ ∑ _v ∈ B \ R,nu*m := by
        apply sum_le_sum
        intro v hv'
        have hMem := mem_sdiff.mp hv'
        have hn : ¬ nu*(B.card : ℝ) ≤ localCount H S v :=
          fun hh => hMem.2 (mem_filter.mpr ⟨hMem.1,hh⟩)
        rw [hBcard] at hn
        exact (lt_of_not_ge hn).le
      _ = ((B \ R).card : ℝ)*(nu*m) := by simp
      _ ≤ _ := by
        have hc : ((B \ R).card : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast card_le_card (sdiff_subset : B \ R ⊆ B)
        rw [hBcard] at hc
        have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hv.le hm.le)
        nlinarith only [hh]
  have h1 := mass_sdiff H S B R hR
  have h2 := mass_sdiff H R A S hS
  rw [mass_opposite H c hB i S hS,mass_regular H d hReg] at h1
  have ho : mass H R A = mass H R univ := by
    have hh := mass_opposite H c hB (!i) R hR
    simpa only [Bool.not_not] using hh
  rw [ho,mass_regular H d hReg,mass_comm H R S] at h2
  have hRev : mass H R (A \ S) ≤ 2*nu*m^2 := by
    change (R.card : ℝ) < (S.card : ℝ)+nu*m at hFail
    have hDiff : (R.card : ℝ)-(S.card : ℝ) ≤ nu*m := by linarith
    have hMul := mul_le_mul_of_nonneg_left hDiff (Nat.cast_nonneg d : (0:ℝ) ≤ _)
    have hMul' := mul_le_mul_of_nonneg_right hD (mul_nonneg hv.le hm.le)
    nlinarith only [h1,h2,hBad,hMul,hMul']
  let T := S ∪ R
  have hCut := bip_cut H c hB i S R hS hR
  have hUpper : cutMass H (cutLabel T) ≤ 6*nu*m^2 := by
    rw [cutMass_set]
    change mass H T Tᶜ = _ at hCut
    linarith only [hCut,hBad,hRev]
  have hLo : tau*m ≤ (T.card : ℝ) := by
    have hCard : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast card_le_card (subset_union_left : S ⊆ T)
    exact hlo.trans hCard
  have hHi : tau*m ≤ (Tᶜ.card : ℝ) := by
    have hSub : A \ S ⊆ Tᶜ := by
      intro v hv'
      have hh := mem_sdiff.mp hv'
      apply mem_compl.mpr
      intro hu
      rcases mem_union.mp hu with hu|hu
      · exact hh.2 hu
      · exact disjoint_left.mp (side_disjoint c i) hh.1 (hR hu)
    have hCard : ((A \ S).card : ℝ) ≤ (Tᶜ.card : ℝ) := by exact_mod_cast card_le_card hSub
    have hs : ((A \ S).card : ℝ)+(S.card : ℝ) = m := by
      have hh := card_sdiff_add_card_inter A S
      rw [inter_eq_right.mpr hS] at hh
      dsimp only [m]
      exact_mod_cast hh
    change (S.card : ℝ) ≤ (1-tau)*m at hhi
    linarith only [hCard,hs,hhi]
  have hLower := iron_cutMass_lower H (kappa*m) (tau*m)
    (mul_pos hk hm) (mul_pos ht hm) (mul_le_mul_of_nonneg_right htk hm.le)
    hIron (cutLabel T) (by rwa [side_cutLabel_false]) (by rwa [side_cutLabel_true])
  have hp := mul_lt_mul_of_pos_right hPay (sq_pos_of_pos hm)
  nlinarith only [hLower,hUpper,hp]

theorem crossing_is_bipartite (G : SimpleGraph V) (c : V → Bool) :
    Bipartite (crossing G c) c := fun _ _ h => h.2

end DenseLovasz.BipartiteExpansion
