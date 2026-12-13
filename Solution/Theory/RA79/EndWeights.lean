/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TightSix

/-!
# Bounding the number of high samples that can target a low support

At equality in the six-point test, each low support can receive at most
four of the high targets, counting both red signs separately.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal Filter
variable {X : Type*} {M : code.Rep X} {b : ℕ}

/-- The high sample is chosen first. -/
def Hits (i : Index M b) (j : Index M (7 - b)) : Prop :=
  ∀ᶠ r in U X, j.val ((pick i).val r)

variable (k : Blue b)
include k

theorem idxBlock (i : Index M b) : Block M i.val := by
  rw [← picked i]
  exact (limit ((far i).fresh k)).allFrom.block

/-- Retain both endpoint supports in a simultaneous return. -/
theorem Hits.ret {i : Index M b} {j : Index M (7 - b)} (h : Hits i j) :
    ∃ (A D W : Vertex M) (r : ℕ), A.val = j.val ∧ D.val = i.val ∧
      Vertex.EndReturn A D W b r := by
  let A := point ((far j).fresh (br k))
  let D := point ((far i).fresh k)
  have la : A.val = j.val := picked j
  have hd : D.val = i.val := picked i
  have r : Red ((pick i).L (pick j)) := by
    apply (pick j).tests.hit.mpr
    rwa [picked j]
  have joint : Vertex.JointEdge A D b (3 - (pick i).L (pick j)) := by
    intro F
    obtain ⟨t,⟨o,f⟩,e⟩ := (((far i).ext k F).and (labels (pick i) (pick j))).exists
    obtain ⟨s,⟨u,g⟩,v⟩ := (((far j).ext (br k) F).and e).exists
    exact ⟨_,u,_,o,rev r v,g,f⟩
  obtain ⟨W,w⟩ := joint.complete k (rr r)
  exact ⟨A,D,W,_,la,hd,w⟩

/-- The middle block covers the complement of the endpoint supports.
A point outside the low and middle blocks cannot precede in blue any
point outside the high and middle blocks. -/
theorem Hits.cut [Nonempty X] {i : Index M b} {j : Index M (7 - b)} (h : Hits i j) :
    ∃ (B : X → Prop) (z : X), Block M B ∧
      (∀ x, i.val x ∨ j.val x ∨ B x) ∧
      ∀ x, ¬ i.val x → M.L z x = b → B x := by
  obtain ⟨A,D,W,_,la,hd,w⟩ := h.ret k
  have wb := W.property.allFrom.block
  obtain ⟨_,test⟩ := blockTest M
  obtain ⟨z,_,a,c⟩ := test _ _ (idxBlock (br k) j) wb
  rw [← la] at a
  rw [← hd,← la]
  refine ⟨W.val,z,wb,fun x ↦ ?_,fun x dx e ↦ by_contra fun n ↦ w.order dx n a c e⟩
  rcases w.cover x with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  exact .inr (.inr h)

variable [Fintype (Index M b)] (no : ¬ FixedAnchor M b)
  (n : Fintype.card (Index M b) = 12)
include no n

/-- A low support which is the only low target of one generic
high sample is reached by at most two high supports. -/
theorem singletonRow [Nonempty X] (j : Index M (7 - b)) (a : Index M b)
    (one : ∀ᶠ r in U X, ∀ y, Red (M.L ((pick a).val r) y) → ¬ j.val y) :
    ∃ t, ∀ i, Hits i j → i.val t := by
  choose P Q p q cover using fun i : Index M b ↦ outsideSupport k i
  obtain ⟨x,y,t,l,w,r,s,px,py,yr,xl,yt,rl,lt,tw,ws,tx,wy,sx,only⟩ :=
    tightSample k no n p q cover ((far a).fresh k)
      (P := fun x ↦ ∀ y, Red (M.L x y) → ¬ j.val y) one
  refine ⟨t,fun i h ↦ ?_⟩
  obtain ⟨B,_,b,c,_⟩ := h.cut k
  by_contra miss
  have bt := ((c t).resolve_left miss).resolve_left (py _ (.inl yt))
  apply (only i).2
  · by_contra! e
    exact b.forbids rl lt (((c r).resolve_left e.1).resolve_left (py _ (.inl yr)))
      (((c l).resolve_left e.2).resolve_left (px _ (.inl xl))) bt
  · by_contra! e
    exact b.forbids tw ws bt
      (((c w).resolve_left e.1).resolve_left (py _ (.inr (rev (.inl rfl) wy))))
      (((c s).resolve_left e.2).resolve_left (px _ (.inr (rev (.inl rfl) sx))))

/-- For each low support, its high predecessors admit a square
array. Every cell can be charged to one of at most two entries
in its row or one of at most two in its column. -/
private theorem array [Nonempty X] (j : Index M (7 - b)) :
    ∃ z t : Index M b → X, ∀ a i, Hits a j → Hits i j → a.val (z i) ∨ i.val (t a) := by
  classical
  obtain ⟨o⟩ := ‹Nonempty X›
  have aux (i : Index M b) : ∃ (A B : X → Prop) (z : X), Block M A ∧ Block M B ∧
      (∀ x, i.val x ∨ A x ∨ B x) ∧
      (Hits i j → A = j.val ∧ ∀ x, ¬ i.val x → M.L z x = b → B x) := by
    by_cases h : Hits i j
    · obtain ⟨B,z,m,c,f⟩ := h.cut k
      exact ⟨j.val,B,z,idxBlock (br k) j,m,c,fun _ ↦ ⟨rfl,f⟩⟩
    obtain ⟨A,B,p,q,c⟩ := outsideSupport k i
    exact ⟨A,B,o,p,q,c,fun h' ↦ (h h').elim⟩
  choose A B z p q c side using aux
  have row (a : Index M b) : ∃ t, ∀ i, Hits a j → Hits i j → a.val (z i) ∨ i.val t := by
    by_cases h : Hits a j
    case neg => exact ⟨o,fun _ v ↦ (h v).elim⟩
    let f := (far a).fresh k
    let P (x : X) := j.val x ∧ ∀ i, (a.val (z i) ∨ M.L (z i) x = b) ∧
      (B i x ↔ ∀ᶠ r in U X, B i ((pick a).val r))
    have many : ∀ᶠ r in U X, P ((pick a).val r) := by
      apply h.and
      apply eventually_all.mpr
      intro i
      apply Eventually.and
      · apply ((far a).ext k {z i}).mono
        intro r m
        obtain ⟨e,g⟩ := m.2 _ (Finset.mem_singleton_self _)
        rw [← picked a]
        exact g.imp_left e.mpr
      by_cases u : ∀ᶠ r in U X, B i ((pick a).val r)
      · exact u.mono fun _ v ↦ iff_of_true v u
      exact (Ultrafilter.eventually_not.mpr u).mono fun _ v ↦ iff_of_false v u
    obtain ⟨x,y,t,_,_,_,_,px,py,_,_,yt,_,_,_,_,tx,_,_,avoid⟩ :=
      tightSample k no n p q c f many
    refine ⟨t,fun i _ hit ↦ or_iff_not_imp_left.mpr fun miss ↦ ?_⟩
    obtain ⟨e,g⟩ := side i hit
    have ax : A i x := e.symm ▸ px.1
    have ay : A i y := e.symm ▸ py.1
    have bx := g _ ((avoid i).1 ax) ((px.2 i).1.resolve_left miss)
    have by' := (py.2 i).2.mpr ((px.2 i).2.mp bx)
    exact (c i t).resolve_right fun u ↦ u.elim
      (fun v ↦ (p i).forbids yt tx ay v ax) (fun v ↦ (q i).forbids yt tx by' v bx)
  choose t e using row
  exact ⟨z,t,e⟩

open Classical in
theorem atMostFourHits [Nonempty X] (j : Index M (7 - b)) :
    (Finset.univ.filter fun i ↦ Hits i j).card ≤ 4 := by
  let S := Finset.univ.filter fun i ↦ Hits i j
  obtain ⟨z,t,e⟩ := array k no n j
  have count (x : X) : (∑ a ∈ S, if a.val x then 1 else 0) ≤ 2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (countSupports k no x)
  have one (f : Index M b → X) :
      (∑ i ∈ S, ∑ a ∈ S, if a.val (f i) then 1 else 0) ≤ S.card * 2 := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul S
      (fun i ↦ ∑ a ∈ S, if a.val (f i) then 1 else 0) 2 (fun _ _ ↦ count _)
  have bnd : (∑ _i ∈ S, ∑ _a ∈ S, 1) ≤
      ∑ i ∈ S, ∑ a ∈ S, ((if a.val (z i) then 1 else 0) + (if i.val (t a) then 1 else 0)) := by
    refine Finset.sum_le_sum fun i u ↦ Finset.sum_le_sum fun a v ↦ ?_
    have := e a i (Finset.mem_filter.mp v).2 (Finset.mem_filter.mp u).2
    grind only
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_add_distrib] at bnd
  rw [Finset.sum_comm (f := fun (i a : Index M b) ↦ if i.val (t a) then 1 else 0)] at bnd
  change S.card ≤ 4
  have h := bnd.trans (Nat.add_le_add (one z) (one t))
  by_cases v : S.card = 0
  · omega
  exact Nat.le_of_mul_le_mul_left (show S.card * S.card ≤ S.card * 4 by omega) (by omega)

end RACatalog.S0N2.RA79.UnsignedEnd
