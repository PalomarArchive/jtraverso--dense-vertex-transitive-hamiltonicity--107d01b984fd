/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.Incidence

@[expose] public section

/-! Regular iron-connected graphs far from bipartite are robust expanders.
Local definition is deliberately identical to the pinned Palomar notion
after neighboursIn_eq_filter_card. This module does not import the pinned dependency. -/
namespace DenseLovasz.RobustTransfer
open Finset Islands IronCut Incidence
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def robustN (G : SimpleGraph V) (nu : ℝ) (S : Finset V) : Finset V :=
  univ.filter fun v => nu*(Fintype.card V : ℝ) ≤ localCount G S v

def Robust (G : SimpleGraph V) (nu tau : ℝ) : Prop :=
  ∀ S : Finset V, tau*(Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1-tau)*(Fintype.card V : ℝ) →
    (S.card : ℝ)+nu*(Fintype.card V : ℝ) ≤ ((robustN G nu S).card : ℝ)

def FarBipartite (G : SimpleGraph V) (eta : ℝ) : Prop :=
  ∀ c : V → Bool, eta*(Fintype.card V : ℝ)^2 ≤ internalMass G c

theorem iron_mono (G : SimpleGraph V) (a b : ℝ) (hab : a ≤ b)
    (h : IsIron G b) : IsIron G a := by
  intro c U hU hA hB
  obtain ⟨v,hv,hc⟩ := h c U (hU.trans hab) hA hB
  exact ⟨v,hv,hab.trans_lt hc⟩

theorem card_cast_le (S : Finset V) : (S.card : ℝ) ≤ Fintype.card V := by
  exact_mod_cast card_le_univ S

theorem card_cast_compl (S : Finset V) :
    (S.card : ℝ)+(Sᶜ.card : ℝ) = Fintype.card V := by
  exact_mod_cast card_add_card_compl S

theorem degree_le_order (G : SimpleGraph V) (d : ℕ) (x : V)
    (hreg : ∀ v, vertexDegree G v = d) :
    (d : ℝ) ≤ Fintype.card V := by
  rw [← hreg x]
  exact card_cast_le (univ.filter (G.Adj x))

/-- Scalar-parameter robust bridge, with ordered internal-mass convention.
The strict inequalities explicitly pay for every cut and incidence. -/
theorem robust_of_iron_far (G : SimpleGraph V) [Nonempty V]
    (d : ℕ) (hreg : ∀ v, vertexDegree G v = d)
    (kappa eta nu tau t : ℝ)
    (hk : 0 < kappa) (ht : 0 < t) (hn : 0 < nu)
    (htt : t ≤ tau) (htk : t ≤ kappa)
    (hcut : 6*nu < kappa*t/2)
    (hfarPay : 4*t+3*nu < eta)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hFar : FarBipartite G eta) :
    Robust G nu tau := by
  classical
  intro S hlo hhi
  by_contra! hFail
  let n : ℝ := Fintype.card V
  let R := robustN G nu S
  let X := S∩R
  let W := (S∪R)ᶜ
  have hnPos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hdn : (d : ℝ) ≤ n := degree_le_order G d (Classical.choice ‹Nonempty V›) hreg
  have hA : mass G S Rᶜ ≤ nu*n^2 := by
    have hLocal : ∀ v ∈ Rᶜ, localCount G S v ≤ nu*n := by
      intro v hv
      apply le_of_lt
      apply lt_of_not_ge
      intro h
      exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h := mass_small_non_neighbours G S Rᶜ (nu*n) (by positivity) hLocal
    change mass G S Rᶜ ≤ (nu*n)*n at h
    nlinarith only [h]
  have hEq : mass G R Sᶜ =
      (d : ℝ)*((R.card : ℝ)-(S.card : ℝ)) + mass G S Rᶜ := by
    have h1 := mass_compl G S R
    have h2 := mass_compl G R S
    rw [mass_regular G d hreg,mass_comm G R S] at h2
    rw [mass_regular G d hreg] at h1
    linarith only [h1,h2]
  have hB : mass G R Sᶜ ≤ 2*nu*n^2 := by
    change (R.card : ℝ) < (S.card : ℝ)+nu*n at hFail
    have hm := mul_le_mul_of_nonneg_left
      (show (R.card : ℝ)-(S.card : ℝ) ≤ nu*n by linarith) hd0
    have hm' := mul_le_mul_of_nonneg_right hdn (by positivity : 0 ≤ nu*n)
    nlinarith only [hEq,hA,hm,hm']
  have hCuts := diagonal_cut_bounds G S R
  have hX : cutMass G (cutLabel X) ≤ 6*nu*n^2 := by
    rw [cutMass_set]
    have hh := hCuts.1
    change mass G X Xᶜ ≤ mass G S Rᶜ + mass G R Sᶜ at hh
    linarith only [hh,hA,hB]
  have hW : cutMass G (cutLabel W) ≤ 6*nu*n^2 := by
    rw [cutMass_set]
    have hh := hCuts.2
    rw [mass_comm G Rᶜ S,mass_comm G Sᶜ R] at hh
    simpa only [W,compl_compl] using (show 2*mass G (S∪R)ᶜ (S∪R) ≤ 6*nu*n^2 by linarith only [hh,hA,hB])
    -- end W proof
  have htPos : 0 < t*n := mul_pos ht hnPos
  have htLe : t*n ≤ kappa*n := mul_le_mul_of_nonneg_right htk hnPos.le
  have hStrict : 6*nu*n^2 < (kappa*n)*(t*n)/2 := by
    have h := mul_lt_mul_of_pos_right hcut (sq_pos_of_pos hnPos)
    nlinarith only [h]
  have hScomp : tau*n ≤ (Sᶜ.card : ℝ) := by
    have h := card_cast_compl S
    change (S.card : ℝ) ≤ (1-tau)*n at hhi
    change (S.card : ℝ)+(Sᶜ.card : ℝ)=n at h
    linarith
  have hXcomp : t*n ≤ (Xᶜ.card : ℝ) := by
    have hSub : Sᶜ ⊆ Xᶜ := by
      intro v hv
      exact mem_compl.mpr fun hx => (mem_compl.mp hv) (mem_inter.mp hx).1
    have hc : (Sᶜ.card : ℝ) ≤ (Xᶜ.card : ℝ) := by exact_mod_cast card_le_card hSub
    exact (mul_le_mul_of_nonneg_right htt hnPos.le).trans (hScomp.trans hc)
  have hWcomp : t*n ≤ (Wᶜ.card : ℝ) := by
    have hSub : S ⊆ Wᶜ := by simp [W,subset_union_left]
    have hc : (S.card : ℝ) ≤ (Wᶜ.card : ℝ) := by exact_mod_cast card_le_card hSub
    exact (mul_le_mul_of_nonneg_right htt hnPos.le).trans (hlo.trans hc)
  have small (T : Finset V) (hcomp : t*n ≤ (Tᶜ.card : ℝ))
      (hcutT : cutMass G (cutLabel T) ≤ 6*nu*n^2) :
      (T.card : ℝ) < t*n := by
    by_contra! hT
    have h := iron_cutMass_lower G (kappa*n) (t*n)
      (mul_pos hk hnPos) htPos htLe hIron (cutLabel T)
      (by rwa [side_cutLabel_false]) (by rwa [side_cutLabel_true])
    exact (not_lt_of_ge (hcutT.trans hStrict.le)) h
  have hsX := small X hXcomp hX
  have hsW := small W hWcomp hW
  have hInternal := internal_bound G S R
  have hXmass := mass_le_product G X univ
  have hWmass := mass_le_product G W univ
  rw [card_univ] at hXmass hWmass
  have hpX := mul_lt_mul_of_pos_right hsX hnPos
  have hpW := mul_lt_mul_of_pos_right hsW hnPos
  have hEta := mul_lt_mul_of_pos_right hfarPay (sq_pos_of_pos hnPos)
  have hFar' := hFar (cutLabel S)
  change eta*n^2 ≤ internalMass G (cutLabel S) at hFar'
  change internalMass G (cutLabel S) ≤ mass G S Rᶜ + mass G R Sᶜ +
    2*(mass G X univ + mass G W univ) at hInternal
  change mass G X univ ≤ (X.card : ℝ)*n at hXmass
  change mass G W univ ≤ (W.card : ℝ)*n at hWmass
  nlinarith only [hInternal,hXmass,hWmass,hpX,hpW,hEta,hFar',hA,hB]

end DenseLovasz.RobustTransfer
