/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CompleteCells

/-! # Finite tests for individual neighbours without finiteness of the limit space -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
theorem Limit.contactTest (a : Limit M A) (b : Limit M B) :
    Forces M A (fun x ↦ B x ↔ From M A B) := by
  classical
  by_cases adj : From M A B
  · obtain ⟨F,t⟩ := ((contact free a b).mp adj).reciprocal free (fun _ h ↦ h)
    exact ⟨F,fun z o e ↦ iff_of_true (t z o e) adj⟩
  have n := adj
  unfold From at n
  push Not at n
  obtain ⟨F,t⟩ := n
  refine ⟨F,fun z o e ↦ iff_of_false (fun h ↦ ?_) adj⟩
  obtain ⟨u,m,r⟩ := t z o h
  have := e u m
  tauto

include free in
/-- Contact with a fixed limit is locally constant on the limit space. -/
theorem Limit.nearContact (a : Limit M A) (b : Limit M B) :
    ∃ F : Finset X, ∀ D, Limit M D → (∀ x ∈ F, A x ↔ D x) →
      (From M D B ↔ From M A B) := by
  classical
  obtain ⟨F,f⟩ := a.contactTest free b
  refine ⟨F,fun D d eq ↦ ?_⟩
  obtain ⟨x,o,h,e⟩ := (d.contactTest free b).fromLimit d F
  exact h.symm.trans (f x o (fun u m ↦ (eq u m).trans (e u m)))

include free in
theorem Limit.noLoop (a : Limit M A) : ¬ From M A A := by
  intro loop
  obtain ⟨x,_,u,_⟩ := loop ∅
  obtain ⟨y,_,v,e⟩ := ((a.contactTest free a).fromLimit a) {x}
  have ay := v.mpr loop
  exact loop.independentIntersection a x y ⟨u,u⟩ ⟨ay,ay⟩ ((e x (by simp)).mp u)

private theorem forcePair (p : Forces M A B) (q : Forces M A C) :
    Forces M A (fun x ↦ B x ∧ C x) := by
  classical
  obtain ⟨F,f⟩ := p
  obtain ⟨G,g⟩ := q
  exact ⟨F ∪ G,fun x o e ↦ ⟨f x (fun m ↦ o (Finset.mem_union_left _ m))
    (fun u m ↦ e u (Finset.mem_union_left _ m)),g x (fun m ↦ o (Finset.mem_union_right _ m))
    (fun u m ↦ e u (Finset.mem_union_right _ m))⟩⟩

include free in
/-- A single point of the intersection supplies the seed for saturation. -/
theorem Holes.excludeOfFree (h : Holes M A D) (a : Limit M A) (d : Limit M D)
    (ad : From M D A) (ab : From M A B) (l : Limit M B) (ac : From M A C)
    (c : Limit M C) (cover : ∀ z, A z ∨ B z ∨ C z) : ¬ From M D B := by
  classical
  intro db
  obtain ⟨F,f⟩ := forcePair (a.contactTest free a)
    (forcePair (a.contactTest free l) (a.contactTest free c))
  have pair := forcePair (d.contactTest free a) (d.contactTest free l)
  obtain ⟨t,_,⟨ta,tb⟩,_⟩ := pair.fromLimit d ∅
  obtain ⟨G,g⟩ := pair
  have v := a.finiteExceptions
  obtain ⟨x,o,y,p,n,s,k⟩ := h (insert t (F ∪ G ∪ v.toFinset))
  obtain ⟨xa,xb,xc⟩ := f x (fun m ↦ o (by simp [m])) (fun u m ↦ s u (by simp [m]))
  obtain ⟨ya,yb⟩ := g y (fun m ↦ p (by simp [m])) (fun u m ↦ k u (by simp [m]))
  have ex : External M A x := by
    by_contra bad
    exact o (Finset.mem_insert_of_mem (Finset.mem_union_right _ (v.mem_toFinset.mpr bad)))
  have r := reverseRed M ((s t (by simp)).mp (ta.mpr ad))
  apply n
  rw [ex.saturate ab l.allFrom.block c.allFrom.block cover (mt xa.mp (a.noLoop free))
    (xb.mpr ab) (xc.mpr ac) (ta.mpr ad) (tb.mpr db) r (ya.mpr ad) (yb.mpr db)]
  exact r

end RACatalog.S0N2.RA79.PageCover
