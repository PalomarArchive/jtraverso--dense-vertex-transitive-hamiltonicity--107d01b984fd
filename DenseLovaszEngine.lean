/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.RelationBridge
public import DenseLovasz.PathDecode
public import DenseLovasz.ReferenceRouting
public import DenseLovasz.FinalAssembly
public import OverfullWork.RealDirectedSpanningLinkage
public import OverfullWork.RealRobustSpanningLinkage

@[expose] public section

/-! Actual imports from the pinned Palomar source, not assumed versions
of its results. No independent Hamiltonicity axioms are introduced. -/
namespace DenseLovaszEngine
open Finset
open scoped Classical
open DenseLovasz.MatchingContraction
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem degree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    DenseLovasz.Islands.vertexDegree G x = G.degree x := by
  classical
  unfold DenseLovasz.Islands.vertexDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  apply Finset.ext
  intro y
  -- Explicitly normalize membership, rather than synthesizing the
  -- decidability instance of a filter at a term-level .mp application.
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]

theorem robust_adapter (G : SimpleGraph V) [DecidableRel G.Adj] (nu tau : ℝ)
    (h : DenseLovasz.RobustTransfer.Robust G nu tau) :
    OverfullWork.RobustExpansion.IsRealRobust G nu tau := by
  classical
  have he (S : Finset V) : DenseLovasz.RobustTransfer.robustN G nu S =
      OverfullWork.RobustExpansion.realNeighbourhood G nu S := by
    have hCount (x : V) : DenseLovasz.Incidence.localCount G S x =
        (OverfullWork.PrunedCore.neighboursIn G S x : ℝ) := by
      rw [OverfullWork.RobustExpansion.neighboursIn_eq_filter_card]
      unfold DenseLovasz.Incidence.localCount
      apply congrArg (fun n : ℕ => (n : ℝ))
      apply congrArg Finset.card
      apply Finset.ext
      intro y
      simp only [@Finset.mem_filter]
    unfold DenseLovasz.RobustTransfer.robustN OverfullWork.RobustExpansion.realNeighbourhood
    apply Finset.ext
    intro x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hCount]
  intro S hlo hhi
  rw [← he]
  exact h S hlo hhi

theorem directed_adapter (D : Digraph V) (nu tau : ℝ)
    (h : DirRobust D nu tau) :
    OverfullWork.DirectedRobustExpansion.IsRealRobust D nu tau := by
  exact h

/-- Undirected robust linkage, directly using the Palomar source theorem. -/
theorem undirected_linkage (nu tau alpha : ℝ) (hNu : 0 < nu)
    (hNuTau : nu ≤ tau) (hHierarchy : 256*tau ≤ alpha) (hAlpha : alpha ≤ 1) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      N ≤ Fintype.card W → DenseLovasz.RobustTransfer.Robust G nu tau →
      (∀ v, alpha*(Fintype.card W : ℝ) ≤ (DenseLovasz.Islands.vertexDegree G v : ℝ)) →
      ∀ p : ℕ, 0 < p → (p : ℝ) ≤ nu^4*(Fintype.card W : ℝ) →
      ∀ (a b : Fin p → W), Function.Injective a → Function.Injective b →
        (∀ i j, a i ≠ b j) →
        ∃ P : ∀ i, G.Walk (a i) (b i),
          (∀ i, (P i).IsPath) ∧
          (∀ i j, i ≠ j → ∀ v, v ∈ (P i).support → v ∉ (P j).support) ∧
          ∀ v, ∃ i, v ∈ (P i).support := by
  obtain ⟨N,hN⟩ := OverfullWork.RobustSpanningLinkage.exists_spanning_linkage_threshold.{u}
    nu tau alpha hNu (by linarith only [hNuTau,hHierarchy,hAlpha]) hNuTau hHierarchy hAlpha
  refine ⟨N,?_⟩
  intro W _ _ G _ hn hRob hDeg p hp hpBound a b ha hb hab
  apply hN G hn (robust_adapter G nu tau hRob) ?_ hp hpBound a b ha hb hab
  intro x
  rw [← degree_eq G x]
  exact hDeg x

/-- The directed engine is used at its actual registered-source
signature. The helper is in the pinned commit; its own declaration was
not one of the seven Palomar comparison targets. -/
theorem opposite_side_contracted_linkage
    (nu tau alpha : ℝ) (hNu : 0 < nu) (hNuTau : nu/2 ≤ tau)
    (hHierarchy : 256*tau ≤ alpha/2) (hAlpha : alpha/2 ≤ 1) :
    ∃ N : ℕ, ∀ {A : Type u} {B : Type v}
      [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
      (r : A → B → Prop) (X : Finset A) (Y : Finset B),
      N ≤ Fintype.card A →
      Fintype.card A = Fintype.card B →
      RelRobust r nu tau →
      (∀ a, alpha*(Fintype.card A : ℝ) ≤ (countFrom r univ a : ℝ)) →
      (∀ b, alpha*(Fintype.card A : ℝ) ≤ (countTo r univ b : ℝ)) →
      (X.card : ℝ) ≤ nu*(Fintype.card A : ℝ)/2 →
      (X.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2 →
      (Y.card : ℝ) ≤ alpha*(Fintype.card A : ℝ)/2 →
      1 ≤ nu*(Fintype.card A : ℝ)/2 →
      1 ≤ alpha*(Fintype.card A : ℝ)/2 →
      ∀ k : ℕ, ((k+1 : ℕ) : ℝ) ≤ ((nu/2)/4)^3*(Fintype.card A : ℝ) →
      ∀ (a : Fin (k+1) → A) (b : Fin (k+1) → B),
        Function.Injective a → Function.Injective b →
        (∀ i, a i ∈ X) → (∀ i, b i ∈ Y) →
        ∃ (M : A ≃ B) (tail : Fin (k+1) → List A),
          (∀ x, r x (M x)) ∧
          (∀ i, OverfullWork.DirectedListRoutes.Route (contract r M) (M.symm (b i)) (a i) (tail i) ∧
            (M.symm (b i) :: tail i).Nodup) ∧
          (∀ i j, i ≠ j → List.Disjoint (M.symm (b i) :: tail i) (M.symm (b j) :: tail j)) ∧
          ∀ x, ∃ i, x ∈ M.symm (b i) :: tail i := by
  classical
  obtain ⟨N,hN⟩ := OverfullWork.RobustSpanningLinkage.exists_directed_spanning_linkage_threshold.{u}
    (nu/2) tau (alpha/2) (by positivity) hNuTau hHierarchy hAlpha
  refine ⟨N,?_⟩
  intro A B _ _ _ _ _ r X Y hn hEq hR hA hB hX hXA hYA hOneN hOneA k hp a b ha hb haX hbY
  have hTau : tau ≤ alpha/2 := by
    have hPos : 0 < nu/2 := by positivity
    linarith only [hHierarchy,hNuTau,hPos]
  obtain ⟨M,hM,hAvoid,hRob,hIn,hOut⟩ :=
    exists_contraction r X Y nu tau alpha hEq hNu hTau hR hA hB hX hXA hYA hOneN hOneA
  have hStart : Function.Injective (fun i => M.symm (b i)) := M.symm.injective.comp hb
  have hDistinct : ∀ i j, M.symm (b i) ≠ a j := by
    intro i j hij
    have hEq' : b i = M (a j) := by
      simpa using congrArg M hij
    exact hAvoid (a j) (haX j) (hEq' ▸ hbY i)
  obtain ⟨tail,hPaths,hDis,hCover⟩ :=
    hN (contract r M) hn (directed_adapter _ _ _ hRob)
      hIn hOut k hp (fun i => M.symm (b i)) a hStart ha hDistinct
  exact ⟨M,tail,hM,hPaths,hDis,hCover⟩

/-! The physical version of the bipartite engine. It has no directed
paths in its conclusion; only actual vertex lists of G. -/
open DenseLovasz.RelationBridge DenseLovasz.PathDecode

theorem physical_bipartite_linkage
    (nu tau alpha : ℝ) (hNu : 0 < nu) (hNuTau : nu/2 ≤ tau)
    (hHierarchy : 256*tau ≤ alpha/2) (hAlpha : alpha/2 ≤ 1) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G H : SimpleGraph W) (A B : Finset W) [Nonempty A],
      (∀ x y, H.Adj x y → G.Adj x y) →
      N ≤ A.card → A.card = B.card → Disjoint A B → A ∪ B = univ →
      DenseLovasz.BipartiteExpansion.BipRobust H A B nu tau →
      (∀ a ∈ A, ∀ v, H.Adj a v → v ∈ B) →
      (∀ b ∈ B, ∀ v, H.Adj b v → v ∈ A) →
      (∀ v, alpha*(A.card : ℝ) ≤ (DenseLovasz.Islands.vertexDegree H v : ℝ)) →
      1 ≤ nu*(A.card : ℝ)/2 →
      1 ≤ alpha*(A.card : ℝ)/2 →
      ∀ k : ℕ,
        ((k+1 : ℕ) : ℝ) ≤ ((nu/2)/4)^3*(A.card : ℝ) →
        ((k+1 : ℕ) : ℝ) ≤ nu*(A.card : ℝ)/2 →
        ((k+1 : ℕ) : ℝ) ≤ alpha*(A.card : ℝ)/2 →
        ∀ (a : Fin (k+1) → A) (b : Fin (k+1) → B),
          Function.Injective a → Function.Injective b →
          ∃ P : Fin (k+1) → List W,
            (∀ i, (P i).head? = some (b i).val ∧
              (P i).getLast? = some (a i).val ∧
              (P i).Nodup ∧ (P i).IsChain G.Adj) ∧
            (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
            ∀ v, ∃ i, v ∈ P i := by
  classical
  obtain ⟨N,hN⟩ := opposite_side_contracted_linkage.{u,u} nu tau alpha
    hNu hNuTau hHierarchy hAlpha
  refine ⟨N,?_⟩
  intro W _ _ G H A B _ hGH hn hEq hDis hCover hR hAB hBA hD
    hOneN hOneA k hp hpN hpA a b ha hb
  let X : Finset A := univ.image a
  let Y : Finset B := univ.image b
  have hX : (X.card : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by
    have hCard : X.card ≤ k+1 := by
      simpa [X] using (card_image_le (s := (univ : Finset (Fin (k+1)))) (f := a))
    exact_mod_cast hCard
  have hY : (Y.card : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by
    have hCard : Y.card ≤ k+1 := by
      simpa [Y] using (card_image_le (s := (univ : Finset (Fin (k+1)))) (f := b))
    exact_mod_cast hCard
  have hDA (v : A) : alpha*(Fintype.card A : ℝ) ≤
      (countFrom (rel H A B) univ v : ℝ) := by
    rw [degree_from H A B hAB v,Fintype.card_coe]
    exact hD v.val
  have hDB (v : B) : alpha*(Fintype.card A : ℝ) ≤
      (countTo (rel H A B) univ v : ℝ) := by
    rw [degree_to H A B hBA v,Fintype.card_coe]
    exact hD v.val
  obtain ⟨M,tail,hM,hPaths,hSep,hAll⟩ := hN (rel H A B) X Y
    (by simpa only [Fintype.card_coe] using hn)
    (by simpa only [Fintype.card_coe] using hEq)
    (relation_robust H A B hEq nu tau hR) hDA hDB
    (by simpa only [Fintype.card_coe] using hX.trans hpN)
    (by simpa only [Fintype.card_coe] using hX.trans hpA)
    (by simpa only [Fintype.card_coe] using hY.trans hpA)
    (by simpa only [Fintype.card_coe] using hOneN)
    (by simpa only [Fintype.card_coe] using hOneA) k
    (by simpa only [Fintype.card_coe] using hp)
    a b ha hb (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have hDisj : ∀ (x : A) (y : B), x.val ≠ y.val := by
    intro x y he
    exact Finset.disjoint_left.mp hDis x.property (he.symm ▸ y.property)
  have hC : ∀ v : W, (∃ x : A, x.val = v) ∨ (∃ y : B, y.val = v) := by
    intro v
    have hv : v ∈ A ∪ B := by rw [hCover]; exact mem_univ _
    rcases mem_union.mp hv with hv|hv
    · exact Or.inl ⟨⟨v,hv⟩,rfl⟩
    · exact Or.inr ⟨⟨v,hv⟩,rfl⟩
  exact decode_family G (rel H A B) M Subtype.val Subtype.val
    Subtype.val_injective Subtype.val_injective hDisj hC
    (fun x y h => hGH x.val y.val h) hM a b tail
    (fun i => (hPaths i).1.1) (fun i => (hPaths i).1.2)
    (fun i => (hPaths i).2) hSep hAll

/-! Uniform local interface for the bipartite branch. All
terminal and contraction budgets are absorbed in one order threshold,
depending only on the iron constant and a fixed cap C. -/
open DenseLovasz.Islands DenseLovasz.IronCut DenseLovasz.GlobalIslands
open DenseLovasz.BipartiteExpansion

theorem local_bipartite_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G H : SimpleGraph W) (c : W → Bool),
      (∀ x y, H.Adj x y → G.Adj x y) →
      Bipartite H c → Transitive H →
      (side c false).Nonempty →
      (side c false).card = (side c true).card →
      N ≤ (side c false).card →
      (∀ v, kappa*((side c false).card : ℝ) ≤ (vertexDegree H v : ℝ)) →
      IsIron H (kappa*((side c false).card : ℝ)) →
      ∀ k : ℕ, k+1 ≤ C →
        ∀ (a : Fin (k+1) → (side c false)) (b : Fin (k+1) → (side c true)),
          Function.Injective a → Function.Injective b →
          ∃ P : Fin (k+1) → List W,
            (∀ i, (P i).head? = some (b i).val ∧
              (P i).getLast? = some (a i).val ∧
              (P i).Nodup ∧ (P i).IsChain G.Adj) ∧
            (∀ i j, i ≠ j → List.Disjoint (P i) (P j)) ∧
            ∀ v, ∃ i, v ∈ P i := by
  classical
  let nu := kappa^2/32768
  let tau := kappa/2048
  have hNu : 0 < nu := by dsimp [nu]; positivity
  have hTau : 0 < tau := by dsimp [tau]; positivity
  have hSq : kappa^2 ≤ kappa := by
    have h := mul_le_mul_of_nonneg_left (show kappa ≤ 1 by linarith) hk.le
    nlinarith only [h]
  have hNuTau : nu/2 ≤ tau := by
    dsimp [nu,tau]
    linarith only [hSq,hk]
  have hHierarchy : 256*tau ≤ kappa/2 := by dsimp [tau]; linarith
  have hAlpha : kappa/2 ≤ 1 := by linarith
  have hPay : 6*nu < kappa*tau/2 := by
    dsimp [nu,tau]
    have h := sq_pos_of_pos hk
    nlinarith only [h]
  obtain ⟨N0,hN0⟩ := physical_bipartite_linkage.{u} nu tau kappa
    hNu hNuTau hHierarchy hAlpha
  let scale : ℝ := min (((nu/2)/4)^3) (min (nu/2) (kappa/2))
  have hs : 0 < scale := by
    dsimp [scale]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨N1,hN1⟩ := exists_nat_ge (((C+1 : ℕ) : ℝ)/scale)
  refine ⟨max N0 N1,?_⟩
  intro W _ _ G H c hGH hB hTr hNon hEq hn hDeg hIron k hp a b ha hb
  let A := side c false
  let B := side c true
  have hN0' : N0 ≤ A.card := (le_max_left _ _).trans hn
  have hN1' : (N1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast (show N1 ≤ A.card from (le_max_right _ _).trans hn)
  have hBudget : ((C+1 : ℕ) : ℝ) ≤ scale*(A.card : ℝ) := by
    have h := (div_le_iff₀ hs).mp (hN1.trans hN1')
    simpa only [mul_comm] using h
  have hS1 : scale ≤ ((nu/2)/4)^3 := min_le_left _ _
  have hS2 : scale ≤ nu/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hS3 : scale ≤ kappa/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hm : 0 ≤ (A.card : ℝ) := by positivity
  have hpC : ((k+1 : ℕ) : ℝ) ≤ ((C+1 : ℕ) : ℝ) := by
    exact_mod_cast (show k+1 ≤ C+1 by omega)
  have hOne : (1:ℝ) ≤ ((C+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ C+1 by omega)
  have hP1 := hpC.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS1 hm))
  have hP2 := hpC.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS2 hm))
  have hP3 := hpC.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS3 hm))
  have hO1 : 1 ≤ nu*(A.card : ℝ)/2 := by
    have h := hOne.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS2 hm))
    linarith only [h]
  have hO2 : 1 ≤ kappa*(A.card : ℝ)/2 := by
    have h := hOne.trans (hBudget.trans (mul_le_mul_of_nonneg_right hS3 hm))
    linarith only [h]
  obtain ⟨x,hx⟩ := hNon
  letI : Nonempty A := ⟨⟨x,hx⟩⟩
  let d := vertexDegree H x
  have hReg : ∀ v, vertexDegree H v = d := by
    intro v
    obtain ⟨e,he,hev⟩ := hTr v x
    simpa [d,hev] using degree_aut H e he v
  have hRob : BipRobust H A B nu tau := by
    exact bip_robust_of_iron H c hB false hEq ⟨x,hx⟩ d hReg kappa nu tau
      hk hNu hTau (by dsimp [tau]; linarith) hPay hIron
  have hDis : Disjoint A B := side_disjoint c false
  have hCover : A ∪ B = univ := sides_cover c false
  have hAB : ∀ x ∈ A, ∀ y, H.Adj x y → y ∈ B := by
    intro x hx y hy
    exact neighbors_opposite H c hB false hx hy
  have hBA : ∀ x ∈ B, ∀ y, H.Adj x y → y ∈ A := by
    intro x hx y hy
    exact neighbors_opposite H c hB true hx hy
  exact hN0 G H A B hGH hN0' hEq hDis hCover hRob hAB hBA hDeg hO1 hO2 k
    hP1 (by linarith only [hP2]) (by linarith only [hP3]) a b ha hb

/-! Uniform reference-block router, using the actual pinned
linkage engines. Both branches have the same finite-index interface. -/
open DenseLovasz.ReferenceRouting DenseLovasz.RobustTransfer
open DenseLovasz.BipartiteCore

theorem robust_router_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      N ≤ Fintype.card W →
      Robust G (kappa^3/32768) (kappa/1024) →
      (∀ v, kappa*(Fintype.card W : ℝ) ≤ (vertexDegree G v : ℝ)) →
      Router G C (fun _ _ => True) := by
  classical
  let nu := kappa^3/32768
  let tau := kappa/1024
  have hNu : 0 < nu := by dsimp [nu]; positivity
  have hSq : kappa^2 ≤ kappa := by
    have hh := mul_le_mul_of_nonneg_left (show kappa ≤ 1 by linarith) hk.le
    nlinarith only [hh]
  have hCube : kappa^3 ≤ kappa^2 := by
    have hh := mul_le_mul_of_nonneg_left (show kappa ≤ 1 by linarith) (sq_nonneg kappa)
    nlinarith only [hh]
  have hNuTau : nu ≤ tau := by dsimp [nu,tau]; linarith only [hCube,hSq,hk]
  have hHierarchy : 256*tau ≤ kappa := by dsimp [tau]; linarith
  obtain ⟨N0,hN0⟩ := undirected_linkage.{u} nu tau kappa hNu hNuTau hHierarchy (by linarith)
  have hNu4 : 0 < nu^4 := by positivity
  obtain ⟨N1,hN1⟩ := exists_nat_ge ((C : ℝ)/(nu^4))
  refine ⟨max N0 N1,?_⟩
  intro W _ _ G _ hN hRob hDeg
  intro J _ _ hPos hCap a b ha hb hab _
  let E := Fintype.equivFin J
  have hN1' : (N1 : ℝ) ≤ Fintype.card W := by
    exact_mod_cast (show N1 ≤ Fintype.card W from (le_max_right _ _).trans hN)
  have hPay : (C : ℝ) ≤ nu^4*(Fintype.card W : ℝ) := by
    have hh := (div_le_iff₀ hNu4).mp (hN1.trans hN1')
    simpa only [mul_comm] using hh
  have hBound : (Fintype.card J : ℝ) ≤ nu^4*(Fintype.card W : ℝ) :=
    (by exact_mod_cast hCap : (Fintype.card J : ℝ) ≤ C).trans hPay
  obtain ⟨R,hPath,hDis,hAll⟩ := hN0 G ((le_max_left _ _).trans hN) hRob hDeg
    (Fintype.card J) hPos hBound (a ∘ E.symm) (b ∘ E.symm)
    (ha.comp E.symm.injective) (hb.comp E.symm.injective)
    (fun i j => hab (E.symm i) (E.symm j))
  apply reindex_routes G E a b
  exact ⟨R,hPath,hDis,hAll⟩

theorem bipartite_router_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G H : SimpleGraph W) (c : W → Bool),
      (∀ x y, H.Adj x y → G.Adj x y) →
      Bipartite H c → Transitive H →
      (side c false).Nonempty →
      (side c false).card = (side c true).card →
      N ≤ (side c false).card →
      (∀ v, kappa*((side c false).card : ℝ) ≤ (vertexDegree H v : ℝ)) →
      IsIron H (kappa*((side c false).card : ℝ)) →
      Router G C (fun a b => c a = false ∧ c b = true) := by
  classical
  obtain ⟨N,hN⟩ := local_bipartite_threshold.{u} kappa hk hkSmall C
  refine ⟨N,?_⟩
  intro W _ _ G H c hGH hB hTr hNon hEq hn hDeg hIron
  intro J _ _ hPos hCap a b ha hb hab hColor
  let k := Fintype.card J - 1
  have hK : k+1 = Fintype.card J := by dsimp [k]; omega
  let E : J ≃ Fin (k+1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hK])
  let a' : Fin (k+1) → (side c false) := fun i =>
    ⟨a (E.symm i),mem_filter.mpr ⟨mem_univ _,(hColor (E.symm i)).1⟩⟩
  let b' : Fin (k+1) → (side c true) := fun i =>
    ⟨b (E.symm i),mem_filter.mpr ⟨mem_univ _,(hColor (E.symm i)).2⟩⟩
  have ha' : Function.Injective a' := by
    intro i j h
    exact E.symm.injective (ha (congrArg Subtype.val h))
  have hb' : Function.Injective b' := by
    intro i j h
    exact E.symm.injective (hb (congrArg Subtype.val h))
  obtain ⟨L,hL,hDis,hAll⟩ := hN G H c hGH hB hTr hNon hEq hn hDeg hIron
    k (by rw [hK]; exact hCap) a' b' ha' hb'
  apply reindex_routes G E a b
  exact routes_of_reverse_lists G (a ∘ E.symm) (b ∘ E.symm) L hL hDis hAll

/-- For all large iron-connected transitive blocks we now obtain a
single reference router. In the bipartite branch retain the canonical
cut and crossing graph, also needed for the one-block case. -/
theorem iron_router_threshold (kappa : ℝ) (hk : 0 < kappa)
    (hkSmall : kappa ≤ 1/4) (C : ℕ) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj],
      N ≤ Fintype.card W → Transitive G →
      (∀ v, kappa*(Fintype.card W : ℝ) ≤ (vertexDegree G v : ℝ)) →
      IsIron G (kappa*(Fintype.card W : ℝ)) →
      Router G C (fun _ _ => True) ∨
      ∃ c : W → Bool, CutInvariant G c ∧
        (side c false).Nonempty ∧ (side c true).Nonempty ∧
        (side c false).card = (side c true).card ∧
        (∀ v, (kappa/2)*(Fintype.card W : ℝ) ≤
          (vertexDegree (crossing G c) v : ℝ)) ∧
        Router G C (fun a b => c a = false ∧ c b = true) := by
  classical
  obtain ⟨Nr,hNr⟩ := robust_router_threshold.{u} kappa hk hkSmall C
  obtain ⟨Nb,hNb⟩ := bipartite_router_threshold.{u} kappa hk hkSmall C
  refine ⟨max Nr (2*Nb),?_⟩
  intro W _ _ _ G _ hn hTr hDeg hIron
  rcases dichotomy G hTr kappa hk hkSmall hDeg hIron with hR|⟨c,hInv,h0,h1,hBal,hTrH,hDegH,hIronH⟩
  · exact Or.inl (hNr G ((le_max_left _ _).trans hn) hR hDeg)
  · right
    refine ⟨c,hInv,h0,h1,hBal,hDegH,?_⟩
    have hCard : (side c false).card+(side c true).card = Fintype.card W := by
      have h := card_add_card_compl (side c false)
      rw [side_compl c false] at h
      exact h
    have hTwice : Fintype.card W = 2*(side c false).card := by omega
    have hNb' : Nb ≤ (side c false).card := by
      have h := (le_max_right Nr (2*Nb)).trans hn
      omega
    have hReal : (kappa/2)*(Fintype.card W : ℝ) =
        kappa*((side c false).card : ℝ) := by
      rw [hTwice,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [hReal] at hDegH hIronH
    exact hNb G (crossing G c) c (fun _ _ h => h.1)
      (crossing_is_bipartite G c) hTrH h0 hBal hNb' hDegH hIronH

/-! Unconditional dense vertex-transitive Hamiltonicity target.
All graph-theoretic steps are imported proofs, with the reference
router and assembly proved in this project. -/
open DenseLovasz.FinalAssembly DenseLovasz.CoarseLabels
open DenseLovasz.CoherentRefinement DenseLovasz.Refinement
open DenseLovasz.Parameters

theorem exists_adj_of_positive_degree {W : Type u} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (x : W) (h : 0 < vertexDegree G x) :
    ∃ y, G.Adj x y := by
  classical
  unfold vertexDegree at h
  obtain ⟨y,hy⟩ := Finset.card_pos.mp h
  exact ⟨y,(mem_filter.mp hy).2⟩

/-- Integer-density version of CHM. The threshold is uniform over all
finite vertex types and all connected vertex-transitive graphs. -/
theorem dense_integer (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : ℕ, 3 ≤ N ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) [DecidableRel G.Adj],
        N ≤ Fintype.card W → G.Connected → Transitive G →
        (∀ v, Fintype.card W ≤ k*vertexDegree G v) →
        G.IsHamiltonian := by
  classical
  let R := 16*k^2
  let C := 2*(2*R)^2
  let D := 3*k
  let L := 384*k^3*ironScale k
  have hDpos : 0 < D := by dsimp [D]; omega
  have hLpos : 0 < L := by dsimp [L,ironScale]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hCpos : 1 ≤ C := by
    have hh : 0 < C := by dsimp [C]; positivity
    omega
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast hLpos
  let kappa : ℝ := min (1/4) (min (1/(D:ℝ)) (1/(L:ℝ)))
  have hK : 0 < kappa := by
    dsimp [kappa]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hKsmall : kappa ≤ 1/4 := min_le_left _ _
  have hKD : kappa ≤ 1/(D:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hKL : kappa ≤ 1/(L:ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N0,hRouter⟩ := iron_router_threshold.{u} kappa hK hKsmall C
  let Nloc := max N0 3
  let N := max 3 (max (threshold k) (max (D*Nloc) (4*(2*R)^4+1)))
  refine ⟨N,le_max_left _ _,?_⟩
  intro W _ _ G _ hn hConn hTr hDense
  let n := Fintype.card W
  letI : Nonempty W := hConn.nonempty
  have hLarge : max (threshold k) (max (D*Nloc) (4*(2*R)^4+1)) ≤ n :=
    (le_max_right _ _).trans hn
  have hStructure : threshold k ≤ n := (le_max_left _ _).trans hLarge
  have hOther : max (D*Nloc) (4*(2*R)^4+1) ≤ n :=
    (le_max_right _ _).trans hLarge
  have hLocalScale : D*Nloc ≤ n := (le_max_left _ _).trans hOther
  have hEdgesScale : 4*(2*R)^4 < n := by
    have h := (le_max_right (D*Nloc) (4*(2*R)^4+1)).trans hOther
    omega
  obtain ⟨P,b,hInv,hCount,hb,hIronScale,hBlocks⟩ :=
    eventual_iron_partition G k hk hTr hStructure hDense
  let x0 : W := Classical.choice ‹Nonempty W›
  let b0 := blockLabel P x0
  let U := ↥b0.val
  let H := blockHost G P b0
  let x : U := ⟨x0,blockLabel_mem P x0⟩
  letI : Nonempty U := ⟨x⟩
  letI : DecidableRel H.Adj := Classical.decRel _
  obtain ⟨hTrH,hDH,hIronH⟩ := hBlocks x0
  have hTr' : Transitive H := hTrH
  have hD' : ∀ v : U, n ≤ D*vertexDegree H v := hDH
  have hIron' : IsIron H (b:ℝ) := hIronH
  have hOrderLe : Fintype.card U ≤ n := by
    exact Fintype.card_le_of_injective (fun v : U => v.val) Subtype.val_injective
  have hDegLe : vertexDegree H x ≤ Fintype.card U := by
    unfold vertexDegree
    exact card_le_univ _
  have hM : Nloc ≤ Fintype.card U := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h hDpos
    exact (not_lt_of_ge (hLocalScale.trans ((hD' x).trans
      (Nat.mul_le_mul_left D hDegLe)))) hlt
  have hN0 : N0 ≤ Fintype.card U := (le_max_left _ _).trans hM
  have hThree : 3 ≤ Fintype.card U := (le_max_right _ _).trans hM
  have hOrderPos : 0 < (Fintype.card U : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card U)
  have hDegree : ∀ v : U, kappa*(Fintype.card U : ℝ) ≤ (vertexDegree H v : ℝ) := by
    intro v
    have h : (Fintype.card U : ℝ) ≤ (D:ℝ)*(vertexDegree H v : ℝ) := by
      exact_mod_cast hOrderLe.trans (hD' v)
    calc
      _ ≤ (1/(D:ℝ))*(Fintype.card U : ℝ) :=
        mul_le_mul_of_nonneg_right hKD hOrderPos.le
      _ = (Fintype.card U : ℝ)/(D:ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hDreal).mpr (by simpa only [mul_comm] using h)
  have hIronBudget : kappa*(Fintype.card U : ℝ) ≤ (b:ℝ) := by
    have h : (Fintype.card U : ℝ) ≤ (L:ℝ)*(b:ℝ) := by
      exact_mod_cast hOrderLe.trans hIronScale
    calc
      _ ≤ (1/(L:ℝ))*(Fintype.card U : ℝ) :=
        mul_le_mul_of_nonneg_right hKL hOrderPos.le
      _ = (Fintype.card U : ℝ)/(L:ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hLreal).mpr (by simpa only [mul_comm] using h)
  have hIronNorm : IsIron H (kappa*(Fintype.card U : ℝ)) :=
    iron_mono H _ _ hIronBudget hIron'
  have hR : Fintype.card (Block P) ≤ R := by
    rw [Fintype.card_coe]
    exact hCount
  have hFine : Fintype.card (Block P × Bool) ≤ 2*R := by
    rw [Fintype.card_prod,Fintype.card_bool]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 hR
  have hCoarse : Fintype.card (Block P) ≤ 2*R := by omega
  have hSizeR : 4*(Fintype.card (Block P))^4 < n := by
    have h : 4*(Fintype.card (Block P))^4 ≤ 4*(2*R)^4 := by gcongr
    exact h.trans_lt hEdgesScale
  have hSizeB : 4*(Fintype.card (Block P × Bool))^4 < n := by
    have h : 4*(Fintype.card (Block P × Bool))^4 ≤ 4*(2*R)^4 := by gcongr
    exact h.trans_lt hEdgesScale
  have hCapR : 2*(Fintype.card (Block P))^2 ≤ C := by dsimp [C]; gcongr
  have hCapB : 2*(Fintype.card (Block P × Bool))^2 ≤ C := by dsimp [C]; gcongr
  rcases hRouter H hN0 hTr' hDegree hIronNorm with hRob|⟨c,hCut,h0,h1,hBal,hCrossDeg,hBip⟩
  · by_cases hSingle : Subsingleton (Block P)
    · letI : Subsingleton (Block P) := hSingle
      have hxPos : 0 < vertexDegree H x := by
        have hh := (mul_pos hK hOrderPos).trans_le (hDegree x)
        exact_mod_cast hh
      obtain ⟨y,hxy⟩ := exists_adj_of_positive_degree H x hxPos
      exact single_block_lift G P b0
        (router_cycle H C (fun _ _ => True) hRob hCpos hThree x y hxy trivial)
    · letI : Nontrivial (Block P) := not_subsingleton_iff_nontrivial.mp hSingle
      exact robust_blocks G P hInv hTr hConn.preconnected b0 C hSizeR hCapR hRob
  · by_cases hSingle : Subsingleton (Block P)
    · letI : Subsingleton (Block P) := hSingle
      obtain ⟨a,ha⟩ := h0
      have hca : c a = false := (mem_filter.mp ha).2
      have haPos : 0 < vertexDegree (crossing H c) a := by
        have hh := (mul_pos (show 0 < kappa/2 by positivity) hOrderPos).trans_le (hCrossDeg a)
        exact_mod_cast hh
      obtain ⟨z,haz⟩ := exists_adj_of_positive_degree (crossing H c) a haPos
      have hcz : c z = true := by
        have hne := haz.2
        cases hz : c z <;> simp_all
      exact single_block_lift G P b0
        (router_cycle H C (fun v w => c v = false ∧ c w = true) hBip hCpos hThree
          a z haz.1 ⟨hca,hcz⟩)
    · letI : Nontrivial (Block P) := not_subsingleton_iff_nontrivial.mp hSingle
      have hCut' : LocalCutInvariant G P b0 c := by
        intro e he
        obtain ⟨i,hi⟩ := hCut e he
        refine ⟨i,?_⟩
        intro v
        have h := hi v
        change c v = flipBit i (c (e v)) at h
        calc
          c (e v) = flipBit i (flipBit i (c (e v))) :=
            (flipBit_invol i (c (e v))).symm
          _ = flipBit i (c v) := congrArg (flipBit i) h.symm
      have hSides : ∀ i : Bool, ∃ v : U, c v = i := by
        intro i
        cases i
        · obtain ⟨v,hv⟩ := h0
          exact ⟨v,(mem_filter.mp hv).2⟩
        · obtain ⟨v,hv⟩ := h1
          exact ⟨v,(mem_filter.mp hv).2⟩
      exact bipartite_blocks G P hInv hTr hConn.preconnected b0 C c hCut'
        hSides hSizeB hCapB hBip

/-- Christofides–Hladký–Máthé dense vertex-transitive Hamiltonicity.
No conditional structural, linkage, or assembly hypothesis remains. -/
theorem chm_dense_mathlib (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ N : ℕ, 3 ≤ N ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) [DecidableRel G.Adj],
        N ≤ Fintype.card W → G.Connected → Transitive G →
        (∀ v, alpha*(Fintype.card W : ℝ) ≤ (G.degree v : ℝ)) →
        G.IsHamiltonian := by
  classical
  obtain ⟨k0,hk0⟩ := exists_nat_ge (1/alpha)
  let k := max 2 k0
  have hk : 2 ≤ k := le_max_left _ _
  have hkReal : (k0:ℝ) ≤ (k:ℝ) := by exact_mod_cast le_max_right 2 k0
  have hKA : (1:ℝ) ≤ (k:ℝ)*alpha := (div_le_iff₀ hAlpha).mp (hk0.trans hkReal)
  obtain ⟨N,hN,hTheorem⟩ := dense_integer.{u} k hk
  refine ⟨N,hN,?_⟩
  intro W _ _ G _ hn hConn hTr hDeg
  apply hTheorem G hn hConn hTr
  intro v
  have hh := hDeg v
  rw [← degree_eq G v] at hh
  have h1 := mul_le_mul_of_nonneg_right hKA (Nat.cast_nonneg (Fintype.card W) : (0:ℝ) ≤ _)
  have h2 := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k : (0:ℝ) ≤ _)
  exact_mod_cast (show (Fintype.card W : ℝ) ≤ (k:ℝ)*(vertexDegree G v:ℝ) by
    nlinarith only [h1,h2])

/-- Eventual dense Lovasz Hamilton-path corollary. -/
theorem lovasz_dense_mathlib (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (G : SimpleGraph W) [DecidableRel G.Adj],
        N ≤ Fintype.card W → G.Connected → Transitive G →
        (∀ v, alpha*(Fintype.card W : ℝ) ≤ (G.degree v : ℝ)) →
        ∃ a b : W, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨N,hN,hThm⟩ := chm_dense_mathlib.{u} alpha hAlpha
  refine ⟨N,?_⟩
  intro W _ _ G _ hn hConn hTr hDeg
  have hHam := hThm G hn hConn hTr hDeg
  have hNe : Fintype.card W ≠ 1 := by omega
  obtain ⟨a,p,hp⟩ := hHam hNe
  exact ⟨p.snd,a,p.tail,hp.isHamiltonian_tail⟩

end DenseLovaszEngine
