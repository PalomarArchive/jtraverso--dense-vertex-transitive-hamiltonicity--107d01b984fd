/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseLovasz.GlobalIslands
public import DenseLovasz.IronCut

@[expose] public section

/-! Fixed-budget edge resilience implies iron connectivity in a
vertex-transitive graph. Adaptation of CHM's shrinking-intersection
argument. Work with integer budgets and two disjoint almost-closed sides. -/

namespace DenseLovasz.IronUpgrade
open Finset Islands IronCut GlobalIslands
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No nontrivial cut has maximum crossing degree at most l. -/
def EdgeResilient (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∀ c : V → Bool, LowCut G l c → ∀ x y, c x = c y

noncomputable def out (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  univ.filter fun w => G.Adj v w ∧ w ∉ A

noncomputable def into (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  A.filter (G.Adj v)

noncomputable def holes (A B : Finset V) : Finset V := (A ∪ B)ᶜ

/-- The outside budget counts neighbors in the other side AND the holes.
This choice avoids having to track exceptional vertices under intersections. -/
structure Separator (G : SimpleGraph V) (b : ℕ) where
  A : Finset V
  B : Finset V
  a_nonempty : A.Nonempty
  b_nonempty : B.Nonempty
  disjoint : Disjoint A B
  hole_bound : (holes A B).card ≤ b
  outA : ∀ v ∈ A, (out G A v).card ≤ b
  outB : ∀ v ∈ B, (out G B v).card ≤ b

noncomputable def transport (e : Equiv.Perm V) (A : Finset V) : Finset V :=
  A.map e.toEmbedding

theorem mem_transport (e : Equiv.Perm V) (A : Finset V) (v : V) :
    v ∈ transport e A ↔ e.symm v ∈ A := by
  classical
  unfold transport
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_map.mp h
    have he' : e x = v := he
    rw [← he']
    simpa using hx
  · intro h
    exact mem_map.mpr ⟨e.symm v,h,e.apply_symm_apply v⟩

theorem apply_mem_transport (e : Equiv.Perm V) (A : Finset V) {v : V}
    (hv : v ∈ A) : e v ∈ transport e A := by
  apply (mem_transport e A (e v)).mpr
  simpa using hv

theorem transport_card (e : Equiv.Perm V) (A : Finset V) :
    (transport e A).card = A.card := by
  simp [transport]

theorem transport_holes (e : Equiv.Perm V) (A B : Finset V) :
    holes (transport e A) (transport e B) = transport e (holes A B) := by
  ext v
  simp [holes,mem_transport]

theorem out_transport (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : IsAut G e) (A : Finset V) (v : V) :
    (out G (transport e A) (e v)).card = (out G A v).card := by
  classical
  symm
  unfold out
  apply card_bij (fun w _ => e w)
  · intro w hw
    have hh := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,(he v w).mpr hh.1,?_⟩
    simpa [mem_transport] using hh.2
  · intro w _ z _ hwz
    exact e.injective hwz
  · intro z hz
    have hh := (mem_filter.mp hz).2
    refine ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,e.apply_symm_apply z⟩
    · exact (he v (e.symm z)).mp (by simpa using hh.1)
    · exact fun h => hh.2 ((mem_transport e A z).mpr h)

noncomputable def Separator.map {G : SimpleGraph V} {b : ℕ} (s : Separator G b)
    (e : Equiv.Perm V) (he : IsAut G e) : Separator G b where
  A := transport e s.A
  B := transport e s.B
  a_nonempty := by
    obtain ⟨x,hx⟩ := s.a_nonempty
    exact ⟨e x,apply_mem_transport e s.A hx⟩
  b_nonempty := by
    obtain ⟨x,hx⟩ := s.b_nonempty
    exact ⟨e x,apply_mem_transport e s.B hx⟩
  disjoint := by
    apply disjoint_left.mpr
    intro v hv hw
    exact disjoint_left.mp s.disjoint ((mem_transport e s.A v).mp hv)
      ((mem_transport e s.B v).mp hw)
  hole_bound := by
    rw [transport_holes,transport_card]
    exact s.hole_bound
  outA := by
    intro v hv
    have hh := s.outA (e.symm v) ((mem_transport e s.A v).mp hv)
    have hEq := out_transport G e he s.A (e.symm v)
    simpa using hEq.trans_le hh
  outB := by
    intro v hv
    have hh := s.outB (e.symm v) ((mem_transport e s.B v).mp hv)
    have hEq := out_transport G e he s.B (e.symm v)
    simpa using hEq.trans_le hh

theorem out_mono {G : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) (v : V) :
    out G B v ⊆ out G A v := by
  intro w hw
  obtain ⟨_,hw⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _,hw.1,fun ha => hw.2 (h ha)⟩

theorem out_inter_subset (G : SimpleGraph V) (A C : Finset V) (v : V) :
    out G (A ∩ C) v ⊆ out G A v ∪ out G C v := by
  classical
  intro w hw
  have hh := (mem_filter.mp hw).2
  by_cases hA : w ∈ A
  · exact mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨mem_univ _,hh.1,fun hC => hh.2 (mem_inter.mpr ⟨hA,hC⟩)⟩))
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hh.1,hA⟩))

theorem holes_shrink_subset (A B C D : Finset V) :
    holes (A ∩ C) (B ∪ D) ⊆ holes A B ∪ holes C D := by
  intro v hv
  simp only [holes,mem_compl,mem_union,mem_inter] at hv ⊢
  tauto

/-- Two almost-closed sets containing the same vertex share many neighbors. -/
theorem inter_card_lower (G : SimpleGraph V) (A C : Finset V) (v : V)
    (d b : ℕ) (hDeg : d ≤ vertexDegree G v)
    (ha : (out G A v).card ≤ b) (hc : (out G C v).card ≤ b) :
    d ≤ (A ∩ C).card + 2*b := by
  classical
  have hs : (univ.filter (G.Adj v)) ⊆
      (A ∩ C) ∪ (out G A v ∪ out G C v) := by
    intro w hw
    have hAdj := (mem_filter.mp hw).2
    by_cases hA : w ∈ A
    · by_cases hC : w ∈ C
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hA,hC⟩))
      · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
          (mem_filter.mpr ⟨mem_univ _,hAdj,hC⟩))))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        (mem_filter.mpr ⟨mem_univ _,hAdj,hA⟩))))
  have hCard := card_le_card hs
  have h1 := card_union_le (A ∩ C) (out G A v ∪ out G C v)
  have h2 := card_union_le (out G A v) (out G C v)
  unfold vertexDegree at hDeg
  omega

/-- Intersect the first sides and unite the second sides. The bound
doubles and the first side shrinks by at least q. -/
theorem shrink {G : SimpleGraph V} {b : ℕ} (s t : Separator G b)
    (hMeet : (s.A ∩ t.A).Nonempty) (hMixed : (s.A ∩ t.B).Nonempty)
    (d q : ℕ) (hDeg : ∀ v, d ≤ vertexDegree G v)
    (hGap : q+2*b ≤ d) :
    ∃ u : Separator G (2*b), u.A.card+q ≤ s.A.card := by
  classical
  obtain ⟨w,hw⟩ := hMixed
  have hwA := (mem_inter.mp hw).1
  have hwB := (mem_inter.mp hw).2
  have hMass := inter_card_lower G s.A t.B w d b (hDeg w)
    (s.outA w hwA) (t.outB w hwB)
  have hq : q ≤ (s.A ∩ t.B).card := by omega
  let u : Separator G (2*b) :=
    { A := s.A ∩ t.A
      B := s.B ∪ t.B
      a_nonempty := hMeet
      b_nonempty := by
        obtain ⟨v,hv⟩ := s.b_nonempty
        exact ⟨v,mem_union.mpr (Or.inl hv)⟩
      disjoint := by
        apply disjoint_left.mpr
        intro v ha hb
        rcases mem_union.mp hb with hb|hb
        · exact disjoint_left.mp s.disjoint (mem_inter.mp ha).1 hb
        · exact disjoint_left.mp t.disjoint (mem_inter.mp ha).2 hb
      hole_bound := by
        have hh := card_le_card (holes_shrink_subset s.A s.B t.A t.B)
        have hu := card_union_le (holes s.A s.B) (holes t.A t.B)
        have hs := s.hole_bound
        have ht := t.hole_bound
        omega
      outA := by
        intro v hv
        have hh := card_le_card (out_inter_subset G s.A t.A v)
        have hu := card_union_le (out G s.A v) (out G t.A v)
        have hs := s.outA v (mem_inter.mp hv).1
        have ht := t.outA v (mem_inter.mp hv).2
        omega
      outB := by
        intro v hv
        rcases mem_union.mp hv with hv|hv
        · have hh := card_le_card (out_mono (G := G)
            (subset_union_left : s.B ⊆ s.B ∪ t.B) v)
          have hs := s.outB v hv
          omega
        · have hh := card_le_card (out_mono (G := G)
            (subset_union_right : t.B ⊆ s.B ∪ t.B) v)
          have ht := t.outB v hv
          omega }
  have hDis : Disjoint (s.A ∩ t.A) (s.A ∩ t.B) := by
    apply disjoint_left.mpr
    intro v ha hb
    exact disjoint_left.mp t.disjoint (mem_inter.mp ha).2 (mem_inter.mp hb).2
  have hs : (s.A ∩ t.A) ∪ (s.A ∩ t.B) ⊆ s.A :=
    union_subset inter_subset_left inter_subset_left
  have hc := card_le_card hs
  rw [card_union_of_disjoint hDis] at hc
  refine ⟨u,?_⟩
  change (s.A ∩ t.A).card+q ≤ s.A.card
  omega

/-- If x has more than b neighbors in T, and e x has at most b
neighbors outside A, some vertex of e(T) must lie in A. -/
theorem hit_of_large_into (G : SimpleGraph V) (e : Equiv.Perm V)
    (he : IsAut G e) (x : V) (A T : Finset V) (b : ℕ)
    (hIn : b < (into G T x).card) (hOut : (out G A (e x)).card ≤ b) :
    (A ∩ transport e T).Nonempty := by
  classical
  by_contra hNone
  have hSub : transport e (into G T x) ⊆ out G A (e x) := by
    intro v hv
    have hh := mem_filter.mp ((mem_transport e (into G T x) v).mp hv)
    have hAdj : G.Adj (e x) v := by
      have h := (he x (e.symm v)).mpr hh.2
      simpa using h
    have hn : v ∉ A := by
      intro ha
      exact hNone ⟨v,mem_inter.mpr ⟨ha,(mem_transport e T v).mpr hh.1⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,hAdj,hn⟩
  have hCard := card_le_card hSub
  rw [transport_card] at hCard
  omega

def Mixed {G : SimpleGraph V} {b : ℕ} (s : Separator G b) : Prop :=
  ∃ e : Equiv.Perm V, IsAut G e ∧
    (s.A ∩ transport e s.A).Nonempty ∧ (s.A ∩ transport e s.B).Nonempty

/-- If no mixing automorphism exists, each hole has at most b neighbors
on at least one side, by vertex transitivity. -/
theorem hole_small_side {G : SimpleGraph V} {b : ℕ} (s : Separator G b)
    (hG : Transitive G) (hMix : ¬ Mixed s) (u : V) :
    (into G s.A u).card ≤ b ∨ (into G s.B u).card ≤ b := by
  by_contra! hn
  obtain ⟨a,ha⟩ := s.a_nonempty
  obtain ⟨e,he,hea⟩ := hG u a
  have hOut : (out G s.A (e u)).card ≤ b := by
    rw [hea]
    exact s.outA a ha
  exact hMix ⟨e,he,hit_of_large_into G e he u s.A s.A b hn.1 hOut,
    hit_of_large_into G e he u s.A s.B b hn.2 hOut⟩

/-- Assign holes to a side with small opposite-side degree. The final
ordinary cut has maximum crossing degree at most 2b. -/
theorem finish_cut {G : SimpleGraph V} {b : ℕ} (s : Separator G b)
    (hG : Transitive G) (hMix : ¬ Mixed s) :
    ∃ c : V → Bool, LowCut G (2*b) c ∧ ∃ x y, c x ≠ c y := by
  classical
  let U := holes s.A s.B
  let A' := s.A ∪ U.filter (fun u => (into G s.B u).card ≤ b)
  let c : V → Bool := fun v => decide (v ∈ A')
  have hA : ∀ v ∈ s.A, v ∈ A' := fun v hv => mem_union.mpr (Or.inl hv)
  have hB : ∀ v ∈ s.B, v ∉ A' := by
    intro v hv h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp s.disjoint h hv
    · have hu : v ∈ U := (mem_filter.mp h).1
      exact (mem_compl.mp hu) (mem_union.mpr (Or.inr hv))
  have hU : ∀ v, v ∉ s.A → v ∉ s.B → v ∈ U := by
    intro v ha hb
    exact mem_compl.mpr (fun h => (mem_union.mp h).elim ha hb)
  have hLabelEq (v w : V) (hv : v ∈ A' ↔ w ∈ A') : c v = c w := by
    simp [c,hv]
  refine ⟨c,?_,?_⟩
  · intro v
    unfold crossDegree
    by_cases ha : v ∈ s.A
    · have hSub : crossSet G c v ⊆ out G s.A v := by
        intro w hw
        have hh := (mem_filter.mp hw).2
        exact mem_filter.mpr ⟨mem_univ _,hh.1,fun hwA =>
          hh.2 (hLabelEq v w ⟨fun _ => hA w hwA,fun _ => hA v ha⟩)⟩
      have hh := card_le_card hSub
      have hOut := s.outA v ha
      omega
    · by_cases hb : v ∈ s.B
      · have hSub : crossSet G c v ⊆ out G s.B v := by
          intro w hw
          have hh := (mem_filter.mp hw).2
          exact mem_filter.mpr ⟨mem_univ _,hh.1,fun hwB =>
            hh.2 (hLabelEq v w ⟨fun h => False.elim (hB v hb h),
              fun h => False.elim (hB w hwB h)⟩)⟩
        have hh := card_le_card hSub
        have hOut := s.outB v hb
        omega
      · have hvU := hU v ha hb
        by_cases hIn : (into G s.B v).card ≤ b
        · have hv' : v ∈ A' := mem_union.mpr (Or.inr (mem_filter.mpr ⟨hvU,hIn⟩))
          have hSub : crossSet G c v ⊆ into G s.B v ∪ U := by
            intro w hw
            have hh := (mem_filter.mp hw).2
            by_cases hwA : w ∈ s.A
            · exact False.elim (hh.2 (hLabelEq v w ⟨fun _ => hA w hwA,fun _ => hv'⟩))
            · by_cases hwB : w ∈ s.B
              · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hwB,hh.1⟩))
              · exact mem_union.mpr (Or.inr (hU w hwA hwB))
          have hc := card_le_card hSub
          have hu := card_union_le (into G s.B v) U
          have hbnd : U.card ≤ b := s.hole_bound
          omega
        · have hInA : (into G s.A v).card ≤ b :=
            (hole_small_side s hG hMix v).resolve_right hIn
          have hv' : v ∉ A' := by
            intro h
            rcases mem_union.mp h with h|h
            · exact ha h
            · exact hIn (mem_filter.mp h).2
          have hSub : crossSet G c v ⊆ into G s.A v ∪ U := by
            intro w hw
            have hh := (mem_filter.mp hw).2
            by_cases hwA : w ∈ s.A
            · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hwA,hh.1⟩))
            · by_cases hwB : w ∈ s.B
              · exact False.elim (hh.2 (hLabelEq v w
                  ⟨fun h => False.elim (hv' h),fun h => False.elim (hB w hwB h)⟩))
              · exact mem_union.mpr (Or.inr (hU w hwA hwB))
          have hc := card_le_card hSub
          have hu := card_union_le (into G s.A v) U
          have hbnd : U.card ≤ b := s.hole_bound
          omega
  · obtain ⟨x,hx⟩ := s.a_nonempty
    obtain ⟨y,hy⟩ := s.b_nonempty
    refine ⟨x,y,?_⟩
    simp [c,hA x hx,hB y hy]

/-- Budgeted induction: each mixing step shrinks A by q, and doubles
the outside budget. After K steps, mixing is impossible. -/
theorem force_cut (G : SimpleGraph V) (hG : Transitive G)
    (d q l : ℕ) (hDeg : ∀ v, d ≤ vertexDegree G v)
    (hGap : q+l ≤ d) :
    ∀ K b : ℕ, ∀ s : Separator G b,
      s.A.card < (K+1)*q → 2^(K+1)*b ≤ l →
      ∃ c : V → Bool, LowCut G l c ∧ ∃ x y, c x ≠ c y := by
  intro K
  induction K with
  | zero =>
    intro b s hSize hBud
    have hTwo : 2*b ≤ l := by simpa using hBud
    by_cases hMix : Mixed s
    · obtain ⟨e,he,hMeet,hMixed⟩ := hMix
      obtain ⟨t,ht⟩ := shrink s (s.map e he) hMeet hMixed d q hDeg (by omega)
      simp at hSize
      omega
    · obtain ⟨c,hc,hNot⟩ := finish_cut s hG hMix
      exact ⟨c,fun v => (hc v).trans hTwo,hNot⟩
  | succ K ih =>
    intro b s hSize hBud
    have hPow : 2 ≤ 2^(K+1+1) := by
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^(K+1) := by positivity
      omega
    have hTwo := (Nat.mul_le_mul_right b hPow).trans hBud
    by_cases hMix : Mixed s
    · obtain ⟨e,he,hMeet,hMixed⟩ := hMix
      obtain ⟨t,ht⟩ := shrink s (s.map e he) hMeet hMixed d q hDeg (by omega)
      have hSize' : t.A.card < (K+1)*q := by
        change s.A.card < ((K+1)+1)*q at hSize
        rw [Nat.add_mul,one_mul] at hSize
        omega
      have hBud' : 2^(K+1)*(2*b) ≤ l := by
        rw [← Nat.mul_assoc,← pow_succ]
        exact hBud
      exact ih (2*b) t hSize' hBud'
    · obtain ⟨c,hc,hNot⟩ := finish_cut s hG hMix
      exact ⟨c,fun v => (hc v).trans hTwo,hNot⟩

/-- Convert a failed integer iron test to an almost-closed separator
with doubled outside budget. -/
noncomputable def from_iron_failure (G : SimpleGraph V) (b : ℕ)
    (c : V → Bool) (U : Finset V) (hU : U.card ≤ b)
    (hA : ∃ a, a ∉ U ∧ c a = false)
    (hB : ∃ a, a ∉ U ∧ c a = true)
    (hCross : ∀ v, v ∉ U → (survivingCross G c U v).card ≤ b) :
    Separator G (2*b) where
  A := univ.filter fun v => v ∉ U ∧ c v = false
  B := univ.filter fun v => v ∉ U ∧ c v = true
  a_nonempty := by
    obtain ⟨a,ha,hc⟩ := hA
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha,hc⟩⟩
  b_nonempty := by
    obtain ⟨a,ha,hc⟩ := hB
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha,hc⟩⟩
  disjoint := by
    apply disjoint_left.mpr
    intro v hv hw
    have h1 := (mem_filter.mp hv).2.2
    have h2 := (mem_filter.mp hw).2.2
    simp [h1] at h2
  hole_bound := by
    have hSub : holes (univ.filter fun v => v ∉ U ∧ c v = false)
        (univ.filter fun v => v ∉ U ∧ c v = true) ⊆ U := by
      intro v hv
      by_contra hn
      apply (mem_compl.mp hv)
      cases hc : c v
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hn,hc⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hn,hc⟩))
    have h := card_le_card hSub
    omega
  outA := by
    intro v hv
    have hv' := (mem_filter.mp hv).2
    have hSub : out G (univ.filter fun w => w ∉ U ∧ c w = false) v ⊆
        survivingCross G c U v ∪ U := by
      intro w hw
      have hh := (mem_filter.mp hw).2
      by_cases hu : w ∈ U
      · exact mem_union.mpr (Or.inr hu)
      · apply mem_union.mpr
        left
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _,hh.1,?_⟩,hu⟩
        intro he
        exact hh.2 (mem_filter.mpr ⟨mem_univ _,hu,he.symm.trans hv'.2⟩)
    have h := card_le_card hSub
    have h1 := card_union_le (survivingCross G c U v) U
    have h2 := hCross v hv'.1
    omega
  outB := by
    intro v hv
    have hv' := (mem_filter.mp hv).2
    have hSub : out G (univ.filter fun w => w ∉ U ∧ c w = true) v ⊆
        survivingCross G c U v ∪ U := by
      intro w hw
      have hh := (mem_filter.mp hw).2
      by_cases hu : w ∈ U
      · exact mem_union.mpr (Or.inr hu)
      · apply mem_union.mpr
        left
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _,hh.1,?_⟩,hu⟩
        intro he
        exact hh.2 (mem_filter.mpr ⟨mem_univ _,hu,he.symm.trans hv'.2⟩)
    have h := card_le_card hSub
    have h1 := card_union_le (survivingCross G c U v) U
    have h2 := hCross v hv'.1
    omega

/-- Main integer iron-upgrade gate. All parameters are explicit and the
only structural hypotheses are transitivity, degree, and edge resilience. -/
theorem iron_of_edge_resilient (G : SimpleGraph V)
    (hG : Transitive G) (d q l b K : ℕ)
    (hDeg : ∀ v, d ≤ vertexDegree G v)
    (hGap : q+l ≤ d) (hSize : Fintype.card V < (K+1)*q)
    (hBudget : 2^(K+1)*(2*b) ≤ l)
    (hRes : EdgeResilient G l) : IsIron G (b : ℝ) := by
  classical
  intro c U hU hA hB
  by_contra hNone
  have hUnat : U.card ≤ b := by exact_mod_cast hU
  have hCross : ∀ v, v ∉ U → (survivingCross G c U v).card ≤ b := by
    intro v hv
    by_contra! h
    have hr : (b:ℝ) < ((survivingCross G c U v).card:ℝ) := by exact_mod_cast h
    exact hNone ⟨v,hv,hr⟩
  let s := from_iron_failure G b c U hUnat hA hB hCross
  have hs : s.A.card < (K+1)*q := (card_le_univ s.A).trans_lt hSize
  obtain ⟨cut,hCut,x,y,hNe⟩ := force_cut G hG d q l hDeg hGap K (2*b) s hs hBudget
  exact hNe (hRes cut hCut x y)

end DenseLovasz.IronUpgrade
