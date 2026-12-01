/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.BlockRouting
public import DenseLovasz.CoarseLabels

@[expose] public section

/-! Uniform local routing interface and transport from a reference
block. The engine is supplied separately; no theorem about the
Hamiltonicity of a host is assumed. -/
namespace DenseLovasz.ReferenceRouting

open Finset SimpleGraph
open DenseLovasz.BlockRouting DenseLovasz.PairingInput DenseLovasz.CircuitFusion
open DenseLovasz.CoarseLabels DenseLovasz.CoherentRefinement
open scoped Classical
universe u v
variable {W : Type u} {V : Type u} {I : Type v}

/-- The common output of both linkage engines. -/
def Routes (H : SimpleGraph W) (a b : I → W) : Prop :=
  ∃ P : ∀ i, H.Walk (a i) (b i),
    (∀ i, (P i).IsPath) ∧
    (∀ i j, i ≠ j → List.Disjoint (P i).support (P j).support) ∧
    ∀ x, ∃ i, x ∈ (P i).support

/-- A finite list with certified adjacency and endpoints is the
support of an actual walk. -/
theorem walk_of_chain (H : SimpleGraph W) (tail : List W) (a b : W)
    (hChain : (a :: tail).IsChain H.Adj)
    (hLast : (a :: tail).getLast? = some b) :
    ∃ P : H.Walk a b, P.support = a :: tail := by
  induction tail generalizing a with
  | nil =>
    have he : a = b := by simpa using hLast
    subst b
    exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    have hTail : (x :: xs).getLast? = some b := by
      simpa only [List.getLast?_cons_cons] using hLast
    obtain ⟨P,hP⟩ := ih x hChain.tail hTail
    exact ⟨.cons hChain.rel P,by simp only [SimpleGraph.Walk.support_cons,hP]⟩

theorem walk_of_list (H : SimpleGraph W) (L : List W) (a b : W)
    (hHead : L.head? = some a) (hLast : L.getLast? = some b)
    (hChain : L.IsChain H.Adj) :
    ∃ P : H.Walk a b, P.support = L := by
  cases L with
  | nil => simp at hHead
  | cons x xs =>
    have he : x = a := by simpa using hHead
    subst x
    exact walk_of_chain H xs a b hChain hLast

/-- Convert the bipartite engine's list output to the common walk
interface. The input lists run from b_i to a_i, so reverse the walks. -/
theorem routes_of_reverse_lists (H : SimpleGraph W) (a b : I → W)
    (L : I → List W)
    (hL : ∀ i, (L i).head? = some (b i) ∧ (L i).getLast? = some (a i) ∧
      (L i).Nodup ∧ (L i).IsChain H.Adj)
    (hDis : ∀ i j, i ≠ j → List.Disjoint (L i) (L j))
    (hAll : ∀ x, ∃ i, x ∈ L i) : Routes H a b := by
  classical
  have he : ∀ i, ∃ P : H.Walk (b i) (a i), P.support = L i :=
    fun i => walk_of_list H (L i) (b i) (a i) (hL i).1 (hL i).2.1 (hL i).2.2.2
  choose R hR using he
  refine ⟨fun i => (R i).reverse,?_,?_,?_⟩
  · intro i
    have h : (R i).IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hR i]; exact (hL i).2.2.1)
    exact h.reverse
  · intro i j hij x hx hy
    rw [SimpleGraph.Walk.support_reverse,hR i,List.mem_reverse] at hx
    rw [SimpleGraph.Walk.support_reverse,hR j,List.mem_reverse] at hy
    exact hDis i j hij hx hy
  · intro x
    obtain ⟨i,hi⟩ := hAll x
    exact ⟨i,by rw [SimpleGraph.Walk.support_reverse,hR i,List.mem_reverse]; exact hi⟩

/-- All finite nonempty index sets of cardinal at most C are
supported, with arbitrary endpoint pairs satisfying Allowed. The
universe is the local graph universe, enough for our actual fibers. -/
def Router (H : SimpleGraph W) (C : ℕ) (Allowed : W → W → Prop) : Prop :=
  ∀ (J : Type u) [Fintype J] [DecidableEq J],
    0 < Fintype.card J → Fintype.card J ≤ C →
    ∀ a b : J → W, Function.Injective a → Function.Injective b →
      (∀ i j, a i ≠ b j) → (∀ i, Allowed (a i) (b i)) → Routes H a b

/-- Reindex a Fin family without selecting any new paths. -/
theorem reindex_routes (H : SimpleGraph W) {J : Type u}
    (E : J ≃ I) (a b : J → W)
    (hR : Routes H (a ∘ E.symm) (b ∘ E.symm)) :
    Routes H a b := by
  obtain ⟨R,hPath,hDis,hAll⟩ := hR
  let P : ∀ i : J, H.Walk (a i) (b i) := fun i =>
    (R (E i)).copy (congrArg a (E.symm_apply_apply i))
      (congrArg b (E.symm_apply_apply i))
  have hSupport (i : J) : (P i).support = (R (E i)).support := by
    simp [P,SimpleGraph.Walk.support_copy]
  refine ⟨P,?_,?_,?_⟩
  · intro i
    apply SimpleGraph.Walk.IsPath.mk'
    rw [hSupport i]
    exact (hPath (E i)).support_nodup
  · intro i j hij
    rw [hSupport i,hSupport j]
    exact hDis (E i) (E j) (fun h => hij (E.injective h))
  · intro x
    obtain ⟨i,hi⟩ := hAll x
    exact ⟨E.symm i,by rw [hSupport, E.apply_symm_apply]; exact hi⟩

variable [Fintype V] [DecidableEq V]

/-- Transport a reference linkage along an arbitrary chosen
automorphism from the reference block to the requested block.
The endpoints are pulled back before the engine is called. -/
theorem local_of_reference (G : SimpleGraph V) (P : Setoid V)
    (b0 b : Block P) (D : Transport G (blockLabel P) b0)
    (C : ℕ) (Allowed : (↥b0.val) → (↥b0.val) → Prop)
    (hRoute : Router (blockHost G P b0) C Allowed)
    {T : Type u} [Fintype T] [DecidableEq T]
    (emb : T → V) (block : T → Block P) (color : T → Bool)
    (p : T → T) (hp : Valid block color p)
    (hEmb : Function.Injective emb)
    (hLabel : ∀ t, blockLabel P (emb t) = block t)
    (hHas : ∃ t, block t = b) (hCap : Fintype.card T ≤ C)
    (hAllowed : ∀ i : Fiber block color b false,
      Allowed
        ((blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)).symm
          ⟨emb i.val,(label_iff_mem P _ b).mp ((hLabel i.val).trans i.property.1)⟩)
        ((blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)).symm
          ⟨emb (p i.val),(label_iff_mem P _ b).mp
            ((hLabel (p i.val)).trans ((hp.within i.val).trans i.property.1))⟩)) :
    LocalRoutes G (blockLabel P) emb block color p b := by
  classical
  let J := Fiber block color b false
  let E := blockEquiv (D.perm b) (D.action b) (D.lift b) b0 b (D.base b)
  let a : J → ↥b.val := fun i =>
    ⟨emb i.val,(label_iff_mem P _ b).mp ((hLabel i.val).trans i.property.1)⟩
  let z : J → ↥b.val := fun i =>
    ⟨emb (p i.val),(label_iff_mem P _ b).mp
      ((hLabel (p i.val)).trans ((hp.within i.val).trans i.property.1))⟩
  let ar : J → ↥b0.val := E.symm ∘ a
  let zr : J → ↥b0.val := E.symm ∘ z
  letI : Nonempty J := local_index_nonempty block color p hp b hHas
  have hPos : 0 < Fintype.card J := Fintype.card_pos
  have hSize : Fintype.card J ≤ C := (local_index_card block color b).trans hCap
  have hA : Function.Injective ar := by
    intro i j h
    have he := E.symm.injective h
    exact Subtype.ext (hEmb (congrArg Subtype.val he))
  have hZ : Function.Injective zr := by
    intro i j h
    have he := E.symm.injective h
    exact Subtype.ext (hp.invol.injective (hEmb (congrArg Subtype.val he)))
  have hAZ : ∀ i j, ar i ≠ zr j := by
    intro i j h
    have he := E.symm.injective h
    have hij : i.val = p j.val := hEmb (congrArg Subtype.val he)
    have hci : color i.val = false := i.property.2
    have hcj : color j.val = false := j.property.2
    have hf := hp.flip j.val
    rw [← hij,hci,hcj] at hf
    exact hf rfl
  obtain ⟨R,hPath,hDis,hAll⟩ := hRoute J hPos hSize ar zr hA hZ hAZ hAllowed
  let F : blockHost G P b0 →g G :=
    { toFun := fun x => (E x).val
      map_rel' := fun {x y} h =>
        (blockEquiv_adj (D.perm b) (D.action b) (D.lift b) b0 b (D.base b) x y).mpr h }
  have hFi : Function.Injective F := fun _ _ h => E.injective (Subtype.ext h)
  have hFa (i : J) : F (ar i) = emb i.val :=
    congrArg Subtype.val (E.apply_symm_apply (a i))
  have hFz (i : J) : F (zr i) = emb (p i.val) :=
    congrArg Subtype.val (E.apply_symm_apply (z i))
  let Q : ∀ i : J, G.Walk (emb i.val) (emb (p i.val)) := fun i =>
    ((R i).map F).copy (hFa i) (hFz i)
  have hSupport (i : J) : (Q i).support = (R i).support.map F := by
    simp only [Q,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_map]
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i
    apply SimpleGraph.Walk.IsPath.mk'
    rw [hSupport]
    exact (List.nodup_map_iff hFi).mpr (hPath i).support_nodup
  · intro i v hv
    rw [hSupport] at hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact (label_iff_mem P _ b).mpr (E x).property
  · intro i j hij v hv hw
    rw [hSupport] at hv hw
    obtain ⟨x,hx,hxv⟩ := List.mem_map.mp hv
    obtain ⟨y,hy,hyv⟩ := List.mem_map.mp hw
    have hxy := hFi (hxv.trans hyv.symm)
    exact hDis i j hij hx (hxy.symm ▸ hy)
  · intro v hv
    let x : ↥b.val := ⟨v,(label_iff_mem P v b).mp hv⟩
    obtain ⟨i,hi⟩ := hAll (E.symm x)
    refine ⟨i,?_⟩
    rw [hSupport]
    exact List.mem_map.mpr ⟨E.symm x,hi,congrArg Subtype.val (E.apply_symm_apply x)⟩

end DenseLovasz.ReferenceRouting
