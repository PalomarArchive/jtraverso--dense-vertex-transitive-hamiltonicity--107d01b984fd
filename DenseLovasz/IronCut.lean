/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.Islands

@[expose] public section

/-! The iron-connectivity cut estimate, in an ordered-incidence form
    avoiding quotients by undirected edges. -/
namespace DenseLovasz.IronCut

open Finset Islands
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def survivingCross (G : SimpleGraph V) (c : V → Bool)
    (U : Finset V) (v : V) : Finset V :=
  (crossSet G c v).filter fun w => w ∉ U

/-- Equivalent cut obstruction to simultaneous vertex/edge deletion:
    every nontrivial cut after deleting at most L vertices has
    a surviving vertex incident with more than L surviving crossing edges. -/
def IsIron (G : SimpleGraph V) (L : ℝ) : Prop :=
  ∀ (c : V → Bool) (U : Finset V), (U.card : ℝ) ≤ L →
    (∃ a, a ∉ U ∧ c a = false) →
    (∃ b, b ∉ U ∧ c b = true) →
    ∃ v, v ∉ U ∧ L < ((survivingCross G c U v).card : ℝ)

noncomputable def cutMass (G : SimpleGraph V) (c : V → Bool) : ℝ :=
  ∑ v : V, (crossDegree G c v : ℝ)

noncomputable def side (c : V → Bool) (b : Bool) : Finset V :=
  univ.filter fun v => c v = b

theorem survivingCross_le (G : SimpleGraph V) (c : V → Bool)
    (U : Finset V) (v : V) :
    (survivingCross G c U v).card ≤ crossDegree G c v := by
  unfold survivingCross crossDegree
  exact card_le_card (filter_subset _ _)

/-- A nonempty side larger than U contains a surviving vertex. -/
theorem exists_side_outside (c : V → Bool) (b : Bool) (U : Finset V)
    (h : U.card < (side c b).card) :
    ∃ v, v ∉ U ∧ c v = b := by
  classical
  by_contra hNone
  have hSub : side c b ⊆ U := by
    intro v hv
    by_contra hvU
    exact hNone ⟨v, hvU, (mem_filter.mp hv).2⟩
  exact (not_le_of_gt h) (card_le_card hSub)

/-- L-iron + each side of size >= s (0 < s <= L) forces
    ordered crossing incidence strictly greater than L*s/2.
    Equivalently e(S,Sc) > L*s/4. -/
theorem iron_cutMass_lower (G : SimpleGraph V) (L s : ℝ)
    (hL : 0 < L) (hs : 0 < s) (hsL : s ≤ L)
    (hIron : IsIron G L) (c : V → Bool)
    (h0 : s ≤ ((side c false).card : ℝ))
    (h1 : s ≤ ((side c true).card : ℝ)) :
    L*s/2 < cutMass G c := by
  classical
  by_contra! hCut
  let U : Finset V := univ.filter fun v => L < (crossDegree G c v : ℝ)
  have hProd : (U.card : ℝ)*L ≤ cutMass G c := by
    calc
      _ = ∑ _v ∈ U, L := by simp
      _ ≤ ∑ v ∈ U, (crossDegree G c v : ℝ) := by
        apply sum_le_sum
        intro v hv
        exact ((mem_filter.mp hv).2).le
      _ ≤ _ := by
        unfold cutMass
        exact sum_le_sum_of_subset_of_nonneg (subset_univ U)
          (fun v _ _ => by positivity)
  have hCard : (U.card : ℝ) ≤ s/2 := by
    by_contra! h
    have hMul := mul_lt_mul_of_pos_right h hL
    linarith only [hMul, hProd, hCut]
  have hU : (U.card : ℝ) ≤ L := by linarith
  have hu0 : U.card < (side c false).card := by
    exact_mod_cast (show (U.card : ℝ) < ((side c false).card : ℝ) by linarith)
  have hu1 : U.card < (side c true).card := by
    exact_mod_cast (show (U.card : ℝ) < ((side c true).card : ℝ) by linarith)
  obtain ⟨v, hv, hLarge⟩ := hIron c U hU
    (exists_side_outside c false U hu0) (exists_side_outside c true U hu1)
  have hSmall : (crossDegree G c v : ℝ) ≤ L := by
    apply le_of_not_gt
    intro h
    exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hSurv : ((survivingCross G c U v).card : ℝ) ≤ (crossDegree G c v : ℝ) := by
    exact_mod_cast survivingCross_le G c U v
  exact (not_lt_of_ge (hSurv.trans hSmall)) hLarge

end DenseLovasz.IronCut
