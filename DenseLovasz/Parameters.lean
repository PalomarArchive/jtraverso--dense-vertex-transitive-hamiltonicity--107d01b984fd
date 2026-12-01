/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.CellBridge

@[expose] public section

/-! Explicit eventual integer parameters for the invariant iron partition.
Only one division by the main scale and one by the iron-budget scale. -/
namespace DenseLovasz.Parameters
open Finset Islands Refinement GlobalIslands CellBridge IronCut
open scoped Classical

def scale (k : ℕ) : ℕ := 128*k^3
def ironScale (k : ℕ) : ℕ := 2^(8*k+2)
def threshold (k : ℕ) : ℕ := scale k*(2*ironScale k)

theorem division_bounds (n a : ℕ) (ha : 0 < a) :
    a*(n/a) ≤ n ∧ n < a*(n/a+1) := by
  have hd := Nat.mod_add_div n a
  have hm := Nat.mod_lt n ha
  constructor
  · omega
  · rw [Nat.mul_add,Nat.mul_one]
    omega

structure Params (n k : ℕ) where
  l : ℕ
  R : ℕ
  d0 : ℕ
  D : ℕ
  M : ℕ
  q : ℕ
  b : ℕ
  K : ℕ
  count : R = 16*k^2
  posR : 1 ≤ R
  sourceDegree : k*d0 ≤ n
  reserve : D+(R-1)*l ≤ d0
  codegree : (M+2*l)*n ≤ D*D
  cap : n < (R+1)*M
  gap : q+l ≤ D
  size : n < (K+1)*q
  budget : 2^(K+1)*(2*b) ≤ l
  degreeLinear : n ≤ 3*k*D
  ironLinear : n ≤ (384*k^3*ironScale k)*b
  positiveIron : 0 < b

theorem exists_params (n k : ℕ) (hk : 2 ≤ k) (hn : threshold k ≤ n) :
    Nonempty (Params n k) := by
  let a := scale k
  let p := ironScale k
  let m := n/a
  let b := m/p
  have hkPos : 0 < k := by omega
  have ha : 0 < a := by dsimp [a,scale]; positivity
  have hp : 0 < p := by dsimp [p,ironScale]; positivity
  have haEq : a = 128*k^3 := rfl
  have hpEq : p = 2^(8*k+2) := rfl
  obtain ⟨hLow,hHigh⟩ := division_bounds n a ha
  change a*m ≤ n at hLow
  change n < a*(m+1) at hHigh
  change a*(2*p) ≤ n at hn
  have hm : 2*p ≤ m := by
    by_contra! h
    have h' : m+1 ≤ 2*p := by omega
    have hMul := Nat.mul_le_mul_left a h'
    omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hbLow,hbHigh⟩ := division_bounds m p hp
  change p*b ≤ m at hbLow
  change m < p*(b+1) at hbHigh
  have hbPos : 0 < b := by
    by_cases hz : b = 0
    · rw [hz,zero_add,Nat.mul_one] at hbHigh
      omega
    · exact Nat.pos_of_ne_zero hz
  have h192 : n < 192*k^3*m := by
    have hMul := Nat.mul_le_mul_right (k^3)
      (show 128*(m+1) ≤ 192*m by omega)
    calc
      n < a*(m+1) := hHigh
      _ = (128*(m+1))*k^3 := by rw [haEq]; ring
      _ ≤ (192*m)*k^3 := hMul
      _ = 192*k^3*m := by ring
  have hk2 : 1 ≤ k^2 := by
    have h : 0 < k^2 := by positivity
    omega
  have hk3 : 0 < k^3 := by positivity
  refine ⟨{ l := m
            R := 16*k^2
            d0 := 128*k^2*m
            D := 64*k^2*m
            M := 16*k*m
            q := 32*k^2*m
            b := b
            K := 8*k
            count := rfl
            posR := by omega
            sourceDegree := ?_
            reserve := ?_
            codegree := ?_
            cap := ?_
            gap := ?_
            size := ?_
            budget := ?_
            degreeLinear := ?_
            ironLinear := ?_
            positiveIron := hbPos }⟩
  · calc
      k*(128*k^2*m) = a*m := by rw [haEq]; ring
      _ ≤ n := hLow
  · have hMul := Nat.mul_le_mul_right m (Nat.sub_le (16*k^2) 1)
    calc
      64*k^2*m+(16*k^2-1)*m ≤ 64*k^2*m+(16*k^2)*m :=
        Nat.add_le_add_left hMul _
      _ = 80*k^2*m := by ring
      _ ≤ 128*k^2*m := by
        have h := Nat.mul_le_mul_right (k^2*m) (show 80 ≤ 128 by norm_num)
        simpa only [Nat.mul_assoc] using h
  · have hM : 16*k*m+2*m ≤ 17*k*m := by
      calc
        _ = (16*k+2)*m := by ring
        _ ≤ (17*k)*m := Nat.mul_le_mul_right m (by omega)
        _ = _ := rfl
    calc
      _ ≤ (17*k*m)*(192*k^3*m) :=
        Nat.mul_le_mul hM h192.le
      _ = 3264*(k^2*m)^2 := by ring
      _ ≤ 4096*(k^2*m)^2 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by ring
  · calc
      n < 192*k^3*m := h192
      _ ≤ 256*k^3*m := by
        have h := Nat.mul_le_mul_right (k^3*m) (show 192 ≤ 256 by norm_num)
        simpa only [Nat.mul_assoc] using h
      _ ≤ (16*k^2+1)*(16*k*m) := by
        have h := Nat.mul_le_mul_right (16*k*m) (show 16*k^2 ≤ 16*k^2+1 by omega)
        calc
          _ = (16*k^2)*(16*k*m) := by ring
          _ ≤ _ := h
  · calc
      32*k^2*m+m ≤ 32*k^2*m+k^2*m :=
        Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right m hk2) _
      _ = 33*k^2*m := by ring
      _ ≤ 64*k^2*m := by
        have h := Nat.mul_le_mul_right (k^2*m) (show 33 ≤ 64 by norm_num)
        simpa only [Nat.mul_assoc] using h
  · calc
      n < 192*k^3*m := h192
      _ ≤ 256*k^3*m := by
        have h := Nat.mul_le_mul_right (k^3*m) (show 192 ≤ 256 by norm_num)
        simpa only [Nat.mul_assoc] using h
      _ ≤ (8*k+1)*(32*k^2*m) := by
        have h := Nat.mul_le_mul_right (32*k^2*m) (show 8*k ≤ 8*k+1 by omega)
        calc
          _ = (8*k)*(32*k^2*m) := by ring
          _ ≤ _ := h
  · calc
      2^(8*k+1)*(2*b) = p*b := by rw [hpEq,pow_succ]; ring
      _ ≤ m := hbLow
  · calc
      n ≤ 192*k^3*m := h192.le
      _ = 3*k*(64*k^2*m) := by ring
  · have hmBound : m ≤ 2*p*b := by
      have h' : b+1 ≤ 2*b := by omega
      have hMul := Nat.mul_le_mul_left p h'
      have hEq : p*(2*b) = 2*p*b := by ring
      omega
    calc
      n ≤ 192*k^3*m := h192.le
      _ ≤ (192*k^3)*(2*p*b) := by
        exact Nat.mul_le_mul_left (192*k^3) hmBound
      _ = (384*k^3*ironScale k)*b := by change _ = (384*k^3*p)*b; ring

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Eventual structural conclusion with an explicit threshold and explicit
linear lower bounds; no unproved graph-theoretic premise is included. -/
theorem eventual_iron_partition (G : SimpleGraph V) [Nonempty V]
    (k : ℕ) (hk : 2 ≤ k) (hG : Transitive G)
    (hn : threshold k ≤ Fintype.card V)
    (hDense : ∀ v, Fintype.card V ≤ k*vertexDegree G v) :
    ∃ (P : Setoid V) (b : ℕ),
      Invariant G P ∧ (blocks P).card ≤ 16*k^2 ∧
      0 < b ∧ Fintype.card V ≤ (384*k^3*ironScale k)*b ∧
      ∀ x : V, Transitive (cellGraph G P x) ∧
        (∀ v, Fintype.card V ≤ 3*k*vertexDegree (cellGraph G P x) v) ∧
        IsIron (cellGraph G P x) (b : ℝ) := by
  classical
  obtain ⟨p⟩ := exists_params (Fintype.card V) k hk hn
  have hDeg : ∀ v, p.d0 ≤ vertexDegree G v := by
    intro v
    have h := p.sourceDegree.trans (hDense v)
    by_contra! hnot
    have hm := Nat.mul_le_mul_left k (show vertexDegree G v+1 ≤ p.d0 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega
  obtain ⟨s,_,hs⟩ := exists_iron_partition G p.l p.R p.d0 p.D p.M p.q p.b p.K
    hG p.posR hDeg p.reserve p.codegree p.cap p.gap p.size p.budget
  refine ⟨s.P,p.b,s.invariant,?_,p.positiveIron,p.ironLinear,?_⟩
  · exact s.count.trans_eq p.count
  · intro x
    obtain ⟨hTr,hMin,hIron⟩ := hs x
    refine ⟨hTr,?_,hIron⟩
    intro v
    exact p.degreeLinear.trans (Nat.mul_le_mul_left (3*k) (hMin v))

end DenseLovasz.Parameters
