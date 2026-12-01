/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.ReferenceRouting
public import DenseLovasz.RoutingInput
public import DenseLovasz.OneBlock

@[expose] public section

/-! Instantiate the verified external-terminal system with a single
reference router in each branch. The graph-theoretic input is precisely
the invariant partition, the reference router, and numerical bounds.
No global Hamiltonicity assumption. -/
namespace DenseLovasz.FinalAssembly

open Finset SimpleGraph
open DenseLovasz.GlobalIslands DenseLovasz.Refinement
open DenseLovasz.CoarseLabels DenseLovasz.CoherentRefinement
open DenseLovasz.ReferenceRouting DenseLovasz.BlockRouting
open DenseLovasz.Terminals DenseLovasz.RoutingInput
open DenseLovasz.PairingInput DenseLovasz.CircuitFusion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Multi-block robust branch: the two endpoints of each ordered edge
are given artificial colors by their endpoint bit. -/
theorem robust_blocks (G : SimpleGraph V) [Nonempty V]
    (P : Setoid V) [Nontrivial (Block P)]
    (hInv : Invariant G P) (hTr : Transitive G) (hConn : G.Preconnected)
    (b0 : Block P) (C : ℕ)
    (hSize : 4*(Fintype.card (Block P))^4 < Fintype.card V)
    (hCap : 2*(Fintype.card (Block P))^2 ≤ C)
    (hRoute : Router (blockHost G P b0) C (fun _ _ => True)) :
    G.IsHamiltonian := by
  classical
  let f := blockLabel P
  let parent : Block P → Block P := id
  let Q := externalGraph G f parent
  let color : Terminal Q → Bool := Prod.snd
  have hf : Function.Surjective f := blockLabel_surjective P
  have hParent : Function.Surjective parent := fun b => ⟨b,rfl⟩
  have hAction : CoherentAction G f parent := by
    intro e he
    obtain ⟨s,hs⟩ := blockLabel_invariant G P hInv e he
    exact ⟨s,hs,fun a b => s.injective.eq_iff⟩
  have hBal : ∀ b : Block P,
      Fintype.card (Fiber (parent ∘ cell Q) color b false) =
      Fintype.card (Fiber (parent ∘ cell Q) color b true) := by
    intro b
    exact Fintype.card_congr (robustBalanceEquiv Q parent b)
  obtain ⟨S⟩ := exists_system G f parent hf hParent hConn hTr hAction
    hSize color hBal
  obtain ⟨D⟩ := exists_transport G f hf b0 hTr (blockLabel_invariant G P hInv)
  let emb := endpoint Q S.g
  let block := parent ∘ cell Q
  have hLabel : ∀ t, blockLabel P (emb t) = block t := S.labels
  have hTerminalCap : Fintype.card (Terminal Q) ≤ C := S.cap.trans hCap
  obtain ⟨t,ht⟩ := S.nonemptyBlock b0
  letI : Nonempty (Terminal Q) := ⟨t⟩
  apply assemble G (blockLabel P) emb block color (mate Q) S.pair
    (mate_invol Q) (mate_ne Q) S.valid S.injective hLabel S.differentBlocks
    S.external S.connected
  intro b
  exact local_of_reference G P b0 b D C (fun _ _ => True) hRoute emb block
    color S.pair S.valid S.injective hLabel (S.nonemptyBlock b) hTerminalCap
    (fun _ => trivial)

/-- The fine label's bit is exactly the original reference cut evaluated
on the transported preimage, for every vertex of each actual block. -/
theorem reference_color_at (G : SimpleGraph V) (P : Setoid V)
    (b0 b : Block P) (D : Transport G (blockLabel P) b0)
    (c : ↥b0.val → Bool) (x : ↥b.val) :
    c ((blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)).symm x) =
      (fine D (liftColor P b0 c) x.val).2 := by
  let E := blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)
  have hx : blockLabel P x.val = b := (label_iff_mem P _ b).mpr x.property
  have h := liftColor_at P b0 c (E.symm x)
  change liftColor P b0 c ((D.perm b).symm x.val) = c (E.symm x) at h
  change c (E.symm x) =
    liftColor P b0 c ((D.perm (blockLabel P x.val)).symm x.val)
  rw [hx]
  exact h.symm

set_option maxHeartbeats 2000000 in
/-- Multi-block bipartite branch: use one reference cut coherently.
Regularity of the external cell graph gives equal terminal counts in
the two halves of each block. Every paired path is routed in the
reference core with genuine false-to-true endpoints. -/
theorem bipartite_blocks (G : SimpleGraph V) [Nonempty V]
    (P : Setoid V) [Nontrivial (Block P)]
    (hInv : Invariant G P) (hTr : Transitive G) (hConn : G.Preconnected)
    (b0 : Block P) (C : ℕ) (c : ↥b0.val → Bool)
    (hCut : LocalCutInvariant G P b0 c)
    (hSides : ∀ i : Bool, ∃ x : ↥b0.val, c x = i)
    (hSize : 4*(Fintype.card (Block P × Bool))^4 < Fintype.card V)
    (hCap : 2*(Fintype.card (Block P × Bool))^2 ≤ C)
    (hRoute : Router (blockHost G P b0) C (fun x y => c x = false ∧ c y = true)) :
    G.IsHamiltonian := by
  classical
  obtain ⟨D,hf,hAction⟩ := actual_coherent_refinement G P hInv hTr b0 c hCut hSides
  let f := fine D (liftColor P b0 c)
  let parent : Block P × Bool → Block P := Prod.fst
  let Q := externalGraph G f parent
  let color : Terminal Q → Bool := fun t => (cell Q t).2
  have hParent : Function.Surjective parent := fun b => ⟨(b,false),rfl⟩
  have hAction' : CoherentAction G f parent := hAction
  letI : DecidableRel Q.Adj := Classical.decRel _
  have hReg : ∀ a b, Q.degree a = Q.degree b :=
    external_regular G f parent hf hTr hAction'
  have hBal : ∀ b : Block P,
      Fintype.card (Fiber (parent ∘ cell Q) color b false) =
      Fintype.card (Fiber (parent ∘ cell Q) color b true) := by
    intro b
    -- Construct an actual bijection, without using a cardinal equality
    -- involving the alternative AtColor Fintype instances.
    let L := (halfFiberEquiv Q parent Prod.snd id (fun _ _ => ⟨rfl,rfl⟩)
      (fun a => by cases a; rfl) b false).trans (neighborTerminalEquiv Q (b,false))
    let R := (halfFiberEquiv Q parent Prod.snd id (fun _ _ => ⟨rfl,rfl⟩)
      (fun a => by cases a; rfl) b true).trans (neighborTerminalEquiv Q (b,true))
    have hN : Fintype.card (Q.neighborSet (b,false)) =
        Fintype.card (Q.neighborSet (b,true)) := by
      rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.card_neighborSet_eq_degree]
      exact hReg (b,false) (b,true)
    let N : Q.neighborSet (b,false) ≃ Q.neighborSet (b,true) :=
      Fintype.equivOfCardEq hN
    let E : Fiber (parent ∘ cell Q) color b false ≃
        Fiber (parent ∘ cell Q) color b true :=
      L.trans ((Equiv.prodCongr N (Equiv.refl Bool)).trans R.symm)
    exact @Fintype.card_congr _ _
      (fiberFintype (parent ∘ cell Q) color b false)
      (fiberFintype (parent ∘ cell Q) color b true) E
  obtain ⟨S⟩ := exists_system G f parent hf hParent hConn hTr hAction'
    hSize color hBal
  let emb := endpoint Q S.g
  let block := parent ∘ cell Q
  have hLabel : ∀ t, blockLabel P (emb t) = block t := by
    intro t
    exact congrArg Prod.fst (S.labels t)
  have hColor : ∀ t, (f (emb t)).2 = color t := fun t =>
    congrArg Prod.snd (S.labels t)
  have hTerminalCap : Fintype.card (Terminal Q) ≤ C := S.cap.trans hCap
  obtain ⟨t,ht⟩ := S.nonemptyBlock b0
  letI : Nonempty (Terminal Q) := ⟨t⟩
  apply assemble G (blockLabel P) emb block color (mate Q) S.pair
    (mate_invol Q) (mate_ne Q) S.valid S.injective hLabel S.differentBlocks
    S.external S.connected
  intro b
  apply local_of_reference G P b0 b D C (fun x y => c x = false ∧ c y = true)
    hRoute emb block color S.pair S.valid S.injective hLabel (S.nonemptyBlock b)
    hTerminalCap
  intro i
  let x : ↥b.val :=
    ⟨emb i.val,(label_iff_mem P _ b).mp ((hLabel i.val).trans i.property.1)⟩
  let y : ↥b.val :=
    ⟨emb (S.pair i.val),(label_iff_mem P _ b).mp
      ((hLabel (S.pair i.val)).trans ((S.valid.within i.val).trans i.property.1))⟩
  let E := blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)
  change c (E.symm x) = false ∧ c (E.symm y) = true
  rw [reference_color_at G P b0 b D c x,reference_color_at G P b0 b D c y]
  have hFalse : color i.val = false := i.property.2
  have hFlip := S.valid.flip i.val
  have hTrue : color (S.pair i.val) = true := by
    rw [hFalse] at hFlip
    cases h : color (S.pair i.val)
    · exact False.elim (hFlip h)
    · rfl
  exact ⟨(hColor i.val).trans hFalse,(hColor (S.pair i.val)).trans hTrue⟩

/-- In the one-block branch, request a single adjacent permitted pair
and close its spanning path by the existing edge. -/
theorem router_cycle {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (C : ℕ) (Allowed : W → W → Prop)
    (hRoute : Router H C Allowed) (hC : 1 ≤ C)
    (hOrder : 3 ≤ Fintype.card W) (a b : W)
    (hEdge : H.Adj a b) (hAllow : Allowed a b) :
    H.IsHamiltonian := by
  classical
  let J := ULift.{u} (Fin 1)
  let j0 : J := ⟨0⟩
  have hJ : Fintype.card J = 1 := by simp [J]
  have hPos : 0 < Fintype.card J := by rw [hJ]; decide
  have hCap : Fintype.card J ≤ C := by rwa [hJ]
  have hInj (w : W) : Function.Injective (fun _ : J => w) :=
    fun i j _ => Subsingleton.elim i j
  obtain ⟨R,hPath,hSep,hAll⟩ := hRoute J hPos hCap (fun _ => a) (fun _ => b)
    (hInj a) (hInj b) (fun _ _ => hEdge.ne) (fun _ => hAllow)
  apply DenseLovasz.OneBlock.close_spanning_path H hOrder (R j0) (hPath j0) ?_ hEdge.symm
  intro v
  obtain ⟨i,hi⟩ := hAll v
  have he : i = j0 := Subsingleton.elim _ _
  have hs := congrArg (fun j : J => (R j).support) he
  rw [← hs]
  exact hi

/-- A Hamiltonian reference block is the whole graph when there is
only one coarse block. Transport via the inclusion, which is now a
bijection. -/
theorem single_block_lift (G : SimpleGraph V) (P : Setoid V)
    [Subsingleton (Block P)] (b0 : Block P)
    (hHam : (blockHost G P b0).IsHamiltonian) : G.IsHamiltonian := by
  classical
  let F : blockHost G P b0 →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  have hBij : Function.Bijective F := by
    refine ⟨Subtype.val_injective,?_⟩
    intro v
    have hv : blockLabel P v = b0 := Subsingleton.elim _ _
    exact ⟨⟨v,(label_iff_mem P v b0).mp hv⟩,rfl⟩
  have hCard := Fintype.card_congr (Equiv.ofBijective F hBij)
  intro hOne
  have hNotOne : Fintype.card ↥b0.val ≠ 1 := by
    intro h
    exact hOne (hCard.symm.trans h)
  obtain ⟨x,w,hw⟩ := hHam hNotOne
  exact ⟨F x,w.map F,SimpleGraph.Walk.IsHamiltonianCycle.map hBij hw⟩

end DenseLovasz.FinalAssembly
