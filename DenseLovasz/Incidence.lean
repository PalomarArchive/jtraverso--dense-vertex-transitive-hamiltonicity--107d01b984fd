/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.Parameters

@[expose] public section

/-! Ordered adjacency incidence calculus. All counts are real casts of
finite natural counts. -/
namespace DenseLovasz.Incidence
open Finset Islands IronCut
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def bit (G : SimpleGraph V) (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

noncomputable def rect (G : SimpleGraph V) (S T : Finset V) (x y : V) : ℝ :=
  if x ∈ S ∧ y ∈ T then bit G x y else 0

noncomputable def mass (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ∑ x : V, ∑ y : V, rect G S T x y

noncomputable def localCount (G : SimpleGraph V) (S : Finset V) (x : V) : ℝ :=
  ((S.filter (G.Adj x)).card : ℝ)

theorem bit_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ bit G x y := by
  unfold bit
  split <;> norm_num

theorem rect_nonneg (G : SimpleGraph V) (S T : Finset V) (x y : V) :
    0 ≤ rect G S T x y := by
  unfold rect
  split
  · exact bit_nonneg G x y
  · norm_num

theorem bit_symm (G : SimpleGraph V) (x y : V) :
    bit G x y = bit G y x := by
  simp [bit,G.adj_comm x y]

theorem sum_bit (G : SimpleGraph V) (S : Finset V) (x : V) :
    (∑ y ∈ S, bit G x y) = localCount G S x := by
  simp only [bit,localCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem mass_eq_sum (G : SimpleGraph V) (S T : Finset V) :
    mass G S T = ∑ x ∈ S, localCount G T x := by
  classical
  unfold mass
  have h (x : V) : (∑ y : V, rect G S T x y) =
      if x ∈ S then localCount G T x else 0 := by
    by_cases hx : x ∈ S
    · simp only [rect,hx,true_and,if_true,← sum_filter,sum_bit]
      have hT : (univ.filter fun y => y ∈ T) = T := by
        ext y
        simp only [mem_filter,mem_univ,true_and]
      rw [hT]
    · simp [rect,hx]
  simp_rw [h]
  rw [← sum_filter]
  simp

theorem mass_comm (G : SimpleGraph V) (S T : Finset V) :
    mass G S T = mass G T S := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp [rect,bit_symm G x y,and_comm]

theorem mass_nonneg (G : SimpleGraph V) (S T : Finset V) :
    0 ≤ mass G S T := by
  unfold mass
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => rect_nonneg G S T x y

theorem localCount_le (G : SimpleGraph V) (S : Finset V) (x : V) :
    localCount G S x ≤ (S.card : ℝ) := by
  unfold localCount
  exact_mod_cast card_le_card (filter_subset (G.Adj x) S)

theorem mass_le_product (G : SimpleGraph V) (S T : Finset V) :
    mass G S T ≤ (S.card : ℝ)*(T.card : ℝ) := by
  rw [mass_eq_sum]
  calc
    _ ≤ ∑ _x ∈ S, (T.card : ℝ) :=
      sum_le_sum fun x _ => localCount_le G T x
    _ = _ := by simp

theorem mass_compl (G : SimpleGraph V) (S T : Finset V) :
    mass G S T + mass G S Tᶜ = mass G S univ := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [rect,hx,hy]

theorem mass_regular (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, vertexDegree G x = d) (S : Finset V) :
    mass G S univ = (S.card : ℝ)*d := by
  rw [mass_eq_sum]
  have h (x : V) : localCount G univ x = (d : ℝ) := by
    change (vertexDegree G x : ℝ) = (d : ℝ)
    exact_mod_cast hreg x
  simp [h]

theorem mass_small_non_neighbours (G : SimpleGraph V) (S T : Finset V)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ v ∈ T, localCount G S v ≤ a) :
    mass G S T ≤ a*(Fintype.card V : ℝ) := by
  rw [mass_comm G S T,mass_eq_sum]
  calc
    _ ≤ ∑ _v ∈ T,a := sum_le_sum h
    _ = (T.card : ℝ)*a := by simp
    _ ≤ _ := by
      have hc : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
      simpa only [mul_comm a] using mul_le_mul_of_nonneg_right hc ha

noncomputable def cutLabel (S : Finset V) (x : V) : Bool := decide (x ∈ S)

theorem side_cutLabel_true (S : Finset V) : side (cutLabel S) true = S := by
  ext x
  simp [side,cutLabel]

theorem side_cutLabel_false (S : Finset V) : side (cutLabel S) false = Sᶜ := by
  ext x
  simp [side,cutLabel]

theorem cutMass_eq (G : SimpleGraph V) (c : V → Bool) :
    cutMass G c = ∑ x : V, ∑ y : V, if c x ≠ c y then bit G x y else 0 := by
  unfold cutMass crossDegree crossSet
  apply sum_congr rfl
  intro x _
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl
  intro y _
  by_cases ha : G.Adj x y <;> by_cases hc : c x ≠ c y <;> simp [bit,ha,hc]

theorem cutMass_set (G : SimpleGraph V) (S : Finset V) :
    cutMass G (cutLabel S) = 2*mass G S Sᶜ := by
  rw [cutMass_eq]
  have h (x y : V) : (if cutLabel S x ≠ cutLabel S y then bit G x y else 0) =
      rect G S Sᶜ x y + rect G Sᶜ S x y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [rect,cutLabel,hx,hy]
  simp_rw [h,sum_add_distrib]
  change mass G S Sᶜ + mass G Sᶜ S = _
  rw [mass_comm G Sᶜ S]
  ring

noncomputable def internalMass (G : SimpleGraph V) (c : V → Bool) : ℝ :=
  ∑ x : V, ∑ y : V, if c x = c y then bit G x y else 0

theorem internalMass_set (G : SimpleGraph V) (S : Finset V) :
    internalMass G (cutLabel S) = mass G S S + mass G Sᶜ Sᶜ := by
  unfold internalMass mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [rect,cutLabel,hx,hy]

/-- If a robust neighborhood fails, these two rectangles pay for
the cuts of the diagonal blocks X=S∩R and W=(S∪R)^c. -/
theorem diagonal_cut_bounds (G : SimpleGraph V) (S R : Finset V) :
    mass G (S∩R) (S∩R)ᶜ ≤ mass G S Rᶜ + mass G R Sᶜ ∧
    mass G (S∪R)ᶜ (S∪R) ≤ mass G Rᶜ S + mass G Sᶜ R := by
  classical
  unfold mass
  constructor <;> rw [← sum_add_distrib] <;> apply sum_le_sum <;> intro x _ <;>
    rw [← sum_add_distrib] <;> apply sum_le_sum <;> intro y _ <;>
    by_cases hxS : x ∈ S <;> by_cases hxR : x ∈ R <;>
    by_cases hyS : y ∈ S <;> by_cases hyR : y ∈ R <;>
    simp [rect,hxS,hxR,hyS,hyR,bit_nonneg G x y]

/-- All internal incidences not paid by the two sparse rectangles
touch X or W. Pay for both orientations explicitly. -/
theorem internal_bound (G : SimpleGraph V) (S R : Finset V) :
    internalMass G (cutLabel S) ≤ mass G S Rᶜ + mass G R Sᶜ +
      2*(mass G (S∩R) univ + mass G (S∪R)ᶜ univ) := by
  classical
  rw [internalMass_set]
  have h (x y : V) : rect G S S x y + rect G Sᶜ Sᶜ x y ≤
      rect G S Rᶜ x y + rect G R Sᶜ x y +
      (rect G (S∩R) univ x y + rect G univ (S∩R) x y +
       rect G (S∪R)ᶜ univ x y + rect G univ (S∪R)ᶜ x y) := by
    by_cases hxS : x ∈ S <;> by_cases hxR : x ∈ R <;>
    by_cases hyS : y ∈ S <;> by_cases hyR : y ∈ R <;>
    simp [rect,hxS,hxR,hyS,hyR] <;> linarith [bit_nonneg G x y]
  have hs : (∑ x : V, ∑ y : V, (rect G S S x y + rect G Sᶜ Sᶜ x y)) ≤
      ∑ x : V, ∑ y : V, (rect G S Rᶜ x y + rect G R Sᶜ x y +
      (rect G (S∩R) univ x y + rect G univ (S∩R) x y +
       rect G (S∪R)ᶜ univ x y + rect G univ (S∪R)ᶜ x y)) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
  simp only [sum_add_distrib] at hs
  change mass G S S + mass G Sᶜ Sᶜ ≤ mass G S Rᶜ + mass G R Sᶜ +
    (mass G (S∩R) univ + mass G univ (S∩R) +
      mass G (S∪R)ᶜ univ + mass G univ (S∪R)ᶜ) at hs
  rw [mass_comm G univ (S∩R),mass_comm G univ (S∪R)ᶜ] at hs
  linarith

end DenseLovasz.Incidence
