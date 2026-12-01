/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.RobustTransfer

@[expose] public section

/-! Canonical near-bipartition by majority correction, avoiding the
local optimality proof for a maximum cut. -/
namespace DenseLovasz.CanonicalCut
open Finset Islands IronCut Incidence RobustTransfer GlobalIslands
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def relabel (b x : Bool) : Bool := if b then !x else x

theorem relabel_eq_iff (b x y : Bool) :
    relabel b x = relabel b y ↔ x = y := by
  cases b <;> cases x <;> cases y <;> decide

theorem relabel_ne_iff (b x y : Bool) :
    relabel b x ≠ relabel b y ↔ x ≠ y :=
  not_congr (relabel_eq_iff b x y)

noncomputable def mismatch (c f : V → Bool) : Finset V :=
  univ.filter fun v => c v ≠ f v

noncomputable def labelCount (G : SimpleGraph V) (c : V → Bool)
    (v : V) (i : Bool) : ℝ := localCount G (side c i) v

noncomputable def intDegree (G : SimpleGraph V) (c : V → Bool) (v : V) : ℝ :=
  labelCount G c v (c v)

theorem labelCount_nonneg (G : SimpleGraph V) (c : V → Bool) (v : V) (i : Bool) :
    0 ≤ labelCount G c v i := by
  unfold labelCount localCount
  positivity

theorem labelCount_eq_sum (G : SimpleGraph V) (c : V → Bool)
    (v : V) (i : Bool) :
    labelCount G c v i = ∑ w : V, if c w = i then bit G v w else 0 := by
  classical
  unfold labelCount side
  rw [← sum_bit, sum_filter]

theorem labelCount_total (G : SimpleGraph V) (c : V → Bool) (v : V) :
    labelCount G c v false + labelCount G c v true = (vertexDegree G v : ℝ) := by
  rw [labelCount_eq_sum,labelCount_eq_sum,← sum_add_distrib]
  have h (w : V) : (if c w = false then bit G v w else 0) +
      (if c w = true then bit G v w else 0) = bit G v w := by
    cases hc : c w <;> simp [hc]
  simp_rw [h]
  exact sum_bit G univ v

theorem labelCount_opposite (G : SimpleGraph V) (c : V → Bool) (v : V) (i : Bool) :
    labelCount G c v i + labelCount G c v (!i) = (vertexDegree G v : ℝ) := by
  cases i
  · exact labelCount_total G c v
  · change labelCount G c v true + labelCount G c v false = (vertexDegree G v : ℝ)
    rw [add_comm]
    exact labelCount_total G c v

theorem internal_eq_sum (G : SimpleGraph V) (c : V → Bool) :
    internalMass G c = ∑ v : V, intDegree G c v := by
  unfold internalMass intDegree
  apply sum_congr rfl
  intro v _
  rw [labelCount_eq_sum]
  apply sum_congr rfl
  intro w _
  simp [eq_comm]

theorem intDegree_nonneg (G : SimpleGraph V) (c : V → Bool) (v : V) :
    0 ≤ intDegree G c v := labelCount_nonneg G c v (c v)

/-- Changing the labels of h vertices changes any label-degree by at most h. -/
theorem labelCount_close (G : SimpleGraph V) (c f : V → Bool)
    (v : V) (i : Bool) :
    labelCount G c v i ≤ labelCount G f v i + ((mismatch c f).card : ℝ) := by
  classical
  rw [labelCount_eq_sum,labelCount_eq_sum]
  have hCard : ((mismatch c f).card : ℝ) =
      ∑ w : V, if c w ≠ f w then (1 : ℝ) else 0 := by
    simp only [mismatch,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [hCard,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  cases hc : c w <;> cases hf : f w <;> cases i <;>
    by_cases ha : G.Adj v w <;> simp [hc,hf,bit,ha]

theorem mismatch_symm (c f : V → Bool) : mismatch c f = mismatch f c := by
  ext v
  simp [mismatch,ne_comm]

/-- The mismatch cut is paid for by internal edges of the two labelings. -/
theorem mismatch_cut_bound (G : SimpleGraph V) (c f : V → Bool) :
    cutMass G (cutLabel (mismatch c f)) ≤ internalMass G c + internalMass G f := by
  classical
  rw [cutMass_eq]
  unfold internalMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  cases cx : c x <;> cases cy : c y <;> cases fx : f x <;> cases fy : f y <;>
    simp [cutLabel,mismatch,cx,cy,fx,fy] <;> linarith [bit_nonneg G x y]

def twist (c : V → Bool) (e : Equiv.Perm V) (b : Bool) (v : V) : Bool :=
  relabel b (c (e v))

theorem labelCount_twist (G : SimpleGraph V) (c : V → Bool) (e : Equiv.Perm V)
    (he : IsAut G e) (b : Bool) (v : V) (i : Bool) :
    labelCount G (twist c e b) v (relabel b i) = labelCount G c (e v) i := by
  classical
  unfold labelCount localCount
  have hNat : ((side (twist c e b) (relabel b i)).filter (G.Adj v)).card =
      ((side c i).filter (G.Adj (e v))).card := by
    apply card_bij (fun w _ => e w)
    · intro w hw
      have hh := mem_filter.mp hw
      have hc := (mem_filter.mp hh.1).2
      change relabel b (c (e w)) = relabel b i at hc
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (relabel_eq_iff b (c (e w)) i).mp hc⟩,(he v w).mpr hh.2⟩
    · intro w _ z _ hwz
      exact e.injective hwz
    · intro z hz
      have hh := mem_filter.mp hz
      have hc := (mem_filter.mp hh.1).2
      refine ⟨e.symm z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,
        e.apply_symm_apply z⟩
      · change relabel b (c (e (e.symm z))) = relabel b i
        rw [e.apply_symm_apply,hc]
      · exact (he v (e.symm z)).mp (by simpa using hh.2)
  exact_mod_cast hNat

theorem intDegree_twist (G : SimpleGraph V) (c : V → Bool) (e : Equiv.Perm V)
    (he : IsAut G e) (b : Bool) (v : V) :
    intDegree G (twist c e b) v = intDegree G c (e v) :=
  labelCount_twist G c e he b v (c (e v))

theorem internal_twist (G : SimpleGraph V) (c : V → Bool) (e : Equiv.Perm V)
    (he : IsAut G e) (b : Bool) :
    internalMass G (twist c e b) = internalMass G c := by
  rw [internal_eq_sum,internal_eq_sum]
  simp_rw [intDegree_twist G c e he b]
  exact Equiv.sum_comp e (intDegree G c)

theorem mismatch_flip (c f : V → Bool) :
    mismatch c (fun v => !f v) = (mismatch c f)ᶜ := by
  ext v
  cases hc : c v <;> cases hf : f v <;> simp [mismatch,hc,hf]

/-- A sparse internal-mass labeling aligns with every automorphic copy
up to a global flip, with fewer than t*n disagreements. -/
theorem align (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (kappa eta t : ℝ) (hk : 0 < kappa) (ht : 0 < t)
    (htk : t ≤ kappa) (hPay : 2*eta < kappa*t/2)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2)
    (e : Equiv.Perm V) (he : IsAut G e) :
    ∃ b : Bool, ((mismatch c (twist c e b)).card : ℝ) < t*(Fintype.card V : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  let f := twist c e false
  let D := mismatch c f
  by_cases hSmall : (D.card : ℝ) < t*n
  · exact ⟨false,hSmall⟩
  by_cases hComp : (Dᶜ.card : ℝ) < t*n
  · refine ⟨true,?_⟩
    have hEq : twist c e true = fun v => !f v := by
      funext v
      rfl
    rw [hEq,mismatch_flip]
    exact hComp
  have hLower := iron_cutMass_lower G (kappa*n) (t*n) (mul_pos hk hn)
    (mul_pos ht hn) (mul_le_mul_of_nonneg_right htk hn.le)
    hIron (cutLabel D) (by rw [side_cutLabel_false]; exact le_of_not_gt hComp)
    (by rw [side_cutLabel_true]; exact le_of_not_gt hSmall)
  have hUpper := mismatch_cut_bound G c f
  change cutMass G (cutLabel D) ≤ internalMass G c + internalMass G f at hUpper
  rw [show f = twist c e false by rfl,internal_twist G c e he false] at hUpper
  have hGap := mul_lt_mul_of_pos_right hPay (sq_pos_of_pos hn)
  change internalMass G c ≤ eta*n^2 at hSparse
  nlinarith only [hLower,hUpper,hGap,hSparse]

/-- Opposite of the majority of the original neighbor labels.
A tie is assigned false; the proof rules out ties. -/
noncomputable def repair (G : SimpleGraph V) (c : V → Bool) (v : V) : Bool :=
  decide ((vertexDegree G v : ℝ) < 2*labelCount G c v false)

theorem repair_eq_of_small (G : SimpleGraph V) (c : V → Bool)
    (v : V) (i : Bool)
    (h : 2*labelCount G c v i < (vertexDegree G v : ℝ)) :
    repair G c v = i := by
  classical
  cases i
  · unfold repair
    have hn : ¬ (vertexDegree G v : ℝ) < 2*labelCount G c v false := by linarith
    simp [hn]
  · have ht := labelCount_total G c v
    have hp : (vertexDegree G v : ℝ) < 2*labelCount G c v false := by linarith
    simp [repair,hp]

theorem exists_low_vertex (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (eta : ℝ) (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∃ v : V, intDegree G c v ≤ eta*(Fintype.card V : ℝ) := by
  classical
  by_contra! h
  have hs : (∑ _v : V, eta*(Fintype.card V : ℝ)) < ∑ v : V, intDegree G c v :=
    sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset V).Nonempty) (fun v _ => h v)
  rw [← internal_eq_sum] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  nlinarith only [hs,hSparse]

/-- Uniform minority bound in the original labeling. -/
theorem repair_minority (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (hG : Transitive G) (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hMargin : 2*(eta+t) < kappa)
    (hk : 0 < kappa) (ht : 0 < t) (htk : t ≤ kappa)
    (hPay : 2*eta < kappa*t/2)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∀ v, labelCount G c v (repair G c v) ≤ (eta+t)*(Fintype.card V : ℝ) := by
  classical
  obtain ⟨u,hu⟩ := exists_low_vertex G c eta hSparse
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  intro v
  obtain ⟨e,he,hev⟩ := hG v u
  obtain ⟨b,hb⟩ := align G c kappa eta t hk ht htk hPay hIron hSparse e he
  let f := twist c e b
  have hLow : labelCount G f v (f v) ≤ eta*n := by
    change intDegree G f v ≤ eta*n
    rw [show f = twist c e b by rfl,intDegree_twist G c e he b,hev]
    exact hu
  have hClose := labelCount_close G c f v (f v)
  have hBound : labelCount G c v (f v) ≤ (eta+t)*n := by
    change ((mismatch c f).card : ℝ) < t*n at hb
    linarith
  have hM := mul_lt_mul_of_pos_right hMargin hn
  have heq := repair_eq_of_small G c v (f v) (by
    have hd := hD v
    change kappa*n ≤ (vertexDegree G v : ℝ) at hd
    nlinarith only [hM,hBound,hd])
  rw [heq]
  exact hBound

/-- The repaired partition is invariant under all automorphisms, up to
one global relabeling. It need not be a maximum cut. -/
theorem repair_invariant (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (hG : Transitive G) (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hMargin : 2*(eta+2*t) < kappa)
    (hk : 0 < kappa) (ht : 0 < t) (htk : t ≤ kappa)
    (hPay : 2*eta < kappa*t/2)
    (hIron : IsIron G (kappa*(Fintype.card V : ℝ)))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∀ e : Equiv.Perm V, IsAut G e →
      ∃ b : Bool, ∀ v, repair G c v = relabel b (repair G c (e v)) := by
  classical
  have hMinor := repair_minority G c hG kappa eta t hD
    (by linarith) hk ht htk hPay hIron hSparse
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  intro e he
  obtain ⟨b,hb⟩ := align G c kappa eta t hk ht htk hPay hIron hSparse e he
  refine ⟨b,?_⟩
  intro v
  let f := twist c e b
  let i := relabel b (repair G c (e v))
  have h1 : labelCount G f v i ≤ (eta+t)*n := by
    change labelCount G (twist c e b) v (relabel b (repair G c (e v))) ≤ _
    rw [labelCount_twist G c e he b]
    exact hMinor (e v)
  have h2 := labelCount_close G c f v i
  have hBound : labelCount G c v i ≤ (eta+2*t)*n := by
    change ((mismatch c f).card : ℝ) < t*n at hb
    linarith
  apply repair_eq_of_small G c v i
  have hd := hD v
  change kappa*n ≤ (vertexDegree G v : ℝ) at hd
  have hM := mul_lt_mul_of_pos_right hMargin hn
  nlinarith only [hBound,hd,hM]

/-- Bound the number of corrected vertices via their original internal degrees. -/
theorem repair_mismatch_bound (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hk : 0 < kappa) (hMargin : 2*(eta+t) ≤ kappa)
    (hMinor : ∀ v, labelCount G c v (repair G c v) ≤ (eta+t)*(Fintype.card V : ℝ))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ((mismatch c (repair G c)).card : ℝ) ≤
      (2*eta/kappa)*(Fintype.card V : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  let J := mismatch c (repair G c)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hLow : ∀ v ∈ J, kappa*n/2 ≤ intDegree G c v := by
    intro v hv
    have hne : c v ≠ repair G c v := (mem_filter.mp hv).2
    have heq : repair G c v = !(c v) := by
      cases hc : c v <;> cases hr : repair G c v <;> simp_all
    have hTot := labelCount_opposite G c v (c v)
    have hSmall := hMinor v
    rw [heq] at hSmall
    have hd := hD v
    change kappa*n ≤ (vertexDegree G v : ℝ) at hd
    change labelCount G c v (!(c v)) ≤ (eta+t)*n at hSmall
    have hm := mul_le_mul_of_nonneg_right hMargin hn.le
    unfold intDegree
    nlinarith only [hTot,hSmall,hd,hm]
  have hSum : (J.card : ℝ)*(kappa*n/2) ≤ internalMass G c := by
    calc
      _ = ∑ _v ∈ J, kappa*n/2 := by simp
      _ ≤ ∑ v ∈ J, intDegree G c v := sum_le_sum hLow
      _ ≤ ∑ v : V, intDegree G c v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun v _ _ => intDegree_nonneg G c v)
      _ = _ := (internal_eq_sum G c).symm
  have hScaled : (J.card : ℝ)*kappa ≤ 2*eta*n := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_right h hn
    change internalMass G c ≤ eta*n^2 at hSparse
    nlinarith only [hm,hSum,hSparse]
  change (J.card : ℝ) ≤ (2*eta/kappa)*n
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hk).mpr hScaled

/-- The corrected cut has uniformly small internal degree. -/
theorem repair_internal_bound (G : SimpleGraph V) [Nonempty V] (c : V → Bool)
    (kappa eta t : ℝ)
    (hD : ∀ v, kappa*(Fintype.card V : ℝ) ≤ (vertexDegree G v : ℝ))
    (hk : 0 < kappa) (hMargin : 2*(eta+t) ≤ kappa)
    (hMinor : ∀ v, labelCount G c v (repair G c v) ≤ (eta+t)*(Fintype.card V : ℝ))
    (hSparse : internalMass G c ≤ eta*(Fintype.card V : ℝ)^2) :
    ∀ v, intDegree G (repair G c) v ≤
      (eta+t+2*eta/kappa)*(Fintype.card V : ℝ) := by
  have hJ := repair_mismatch_bound G c kappa eta t hD hk hMargin hMinor hSparse
  intro v
  have hClose := labelCount_close G (repair G c) c v (repair G c v)
  rw [mismatch_symm (repair G c) c] at hClose
  unfold intDegree
  have hM := hMinor v
  linarith only [hClose,hJ,hM]

end DenseLovasz.CanonicalCut
