/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LimitGraph

/-! # Where a prediction of red cannot have any missing edges -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D : X → Prop} {x y t : X}

/-- Both directions at x are witnessed outside A. -/
def External (M : code.Rep X) (A : X → Prop) (x : X) :=
  ∀ d, Red d → ∃ p, ¬ A p ∧ M.L x p = d

theorem Limit.finiteExceptions (a : Limit M A) :
    Set.Finite {x | ¬ External M A x} := by
  apply finiteSide M ∅ _ a.allFrom.block
  intro x n
  unfold External at n
  push Not at n
  obtain ⟨d,r,u⟩ := n
  exact ⟨d,r,fun y e ↦ .inr (by_contra fun v ↦ u y v e)⟩

private theorem blockSign (c : Block M C) (h : C x) (u : C y) (v : C t)
    (r : Red (M.L x y)) (s : Red (M.L x t)) : M.L x y = M.L x t := by
  obtain ⟨d,p,n⟩ := c _ h
  have j := n _ u
  have k := n _ v
  unfold Red at r s p
  omega

/-- In a cover by A,B,C, take x in B and C with both signs outside A.
A single red contact in A and B forces that entire intersection into
the very same signed neighbourhood. No finiteness assumption is needed. -/
theorem External.saturate (h : External M A x) (ab : From M A B)
    (b : Block M B) (c : Block M C) (cover : ∀ z, A z ∨ B z ∨ C z)
    (ax : ¬ A x) (bx : B x) (cx : C x) (at' : A t) (bt : B t)
    (r : Red (M.L x t)) (ay : A y) (by' : B y) : M.L x y = M.L x t := by
  classical
  by_contra n
  obtain ⟨p,u,v⟩ := redPath M r (show x ≠ y from fun e ↦ ax (e ▸ ay)) n
  obtain ⟨q,aq,e⟩ := h _ (rr r)
  have rp : Red (M.L x p) := u.symm ▸ r
  have rq : Red (M.L x q) := e.symm ▸ rr r
  have diff : M.L x t ≠ 3 - M.L x t := by unfold Red at r; omega
  have bq : ¬ B q := fun w ↦ diff ((blockSign b bx bt w r rq).trans e)
  have cq := ((cover q).resolve_left aq).resolve_left bq
  have cp : ¬ C p := fun w ↦ diff (u.symm.trans ((blockSign c cx w cq rp rq).trans e))
  have bp : ¬ B p := by
    intro w
    have g := rev r u
    have s := blockSign b w by' bx (show Red (M.L p y) from v.symm ▸ r) (g.symm ▸ rr r)
    exact diff (v.symm.trans (s.trans g))
  have ap := ((cover p).resolve_right fun l ↦ l.elim bp cp)
  obtain ⟨z,_,bz,k⟩ := ab {t,p,y}
  have tz := (k t (by simp)).mp at'
  have pz := (k p (by simp)).mp ap
  have zy := reverseRed M ((k y (by simp)).mp ay)
  have tx := rev r rfl
  have l := (blockSign b bt bz bx tz (reverseRed M r)).trans tx
  have zt := (rev (rr r) l).trans (rd r)
  have eq := (blockSign b bz by' bt zy (reverseRed M tz)).trans zt
  exact sameRed M (show Red (M.L p y) from v.symm ▸ r) (v.trans eq.symm) pz

variable (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : Set.Finite {P | Limit M P})

include free fin in
/-- If an ordinary y belongs to the intersection, its whole cell
supplies potential first contacts. -/
theorem External.complete (h : External M A x) (cx : Cell M A x) (cy : Cell M D y)
    (ab : From M A B) (l : Limit M B) (c : Block M C)
    (cover : ∀ z, A z ∨ B z ∨ C z) (u : C x) (ay : A y) (by' : B y) :
    Red (M.L x y) := by
  have da := (cy.2 _ cx.1).mp ay
  have db := (cy.2 _ l).mp by'
  have dx := (cx.2 _ cy.1).mpr ((contact free cy.1 cx.1).mp da)
  obtain ⟨t,_,k,e⟩ := (cy.1.cellTest free fin).fromLimit cy.1 {x}
  have r := (e x (by simp)).mp dx
  rw [h.saturate ab l.allFrom.block c cover (mt (cx.2 A cx.1).mp
    (noCellLoop free fin cx.1)) ((cx.2 _ l).mpr ab) u
    ((k.2 _ cx.1).mpr da) ((k.2 _ l).mpr db) r ay by']
  exact r

include free fin in
/-- Any limit supplying a cover with A as centre must be disjoint
at the graph level from every neighbour D of A with recurrent holes. -/
theorem Holes.exclude (h : Holes M A D) (a : Limit M A) (d : Limit M D)
    (ad : From M D A) (ab : From M A B) (l : Limit M B) (ac : From M A C)
    (c : Limit M C) (cover : ∀ z, A z ∨ B z ∨ C z) : ¬ From M D B := by
  classical
  intro db
  obtain ⟨F,f⟩ := a.cellTest free fin
  obtain ⟨G,g⟩ := d.cellTest free fin
  have v := a.finiteExceptions
  obtain ⟨x,o,y,p,n,s,t⟩ := h (F ∪ G ∪ v.toFinset)
  have cx := f x (fun m ↦ o (by simp [m])) (fun u m ↦ s u (by simp [m]))
  have cy := g y (fun m ↦ p (by simp [m])) (fun u m ↦ t u (by simp [m]))
  have ex : External M A x := by
    by_contra k
    exact o (Finset.mem_union_right _ (v.mem_toFinset.mpr k))
  exact n (ex.complete free fin cx cy ab l c.allFrom.block cover ((cx.2 _ c).mpr
    ac) ((cy.2 _ a).mpr ad) ((cy.2 _ l).mpr db))

theorem Centre.first (m : Centre M A B C) : From M A B := by
  intro F
  obtain ⟨x,o,u,e⟩ := m.centre F
  exact ⟨_,o,u.2.1,e⟩

include free fin in
theorem Centre.excludes (m : Centre M A B C) (h : Holes M A D)
    (ad : From M D A) : ¬ From M D B ∧ ¬ From M D C := by
  refine ⟨h.exclude free fin m.centre.limit ad.limit ad m.first m.left.limit
    m.adjacent m.right.limit m.cover,?_⟩
  exact h.exclude free fin m.centre.limit ad.limit ad m.adjacent m.right.limit
    m.first m.left.limit (fun z ↦ by have := m.cover z; tauto)

include free fin in
theorem EndLimit.completeOpposite {b : ℕ} (blue : b = 3 ∨ b = 4)
    (a : EndLimit M A (7 - b)) (l : EndLimit M B b) (ab : From M A B)
    (h : External M A x) (cx : Cell M A x) (cy : Cell M B y) : Red (M.L x y) := by
  obtain ⟨D,d,ad,bd⟩ := EndLimit.linkTriangle free fin blue a l ab
  have ay := (cy.2 _ a.limit).mpr ((contact free a.limit l.limit).mp ab)
  have dy := (cy.2 _ d.limit).mpr bd
  rcases blue with rfl|rfl
  · obtain ⟨C,_,_,_,m⟩ := chooseCentre free fin a d ad true
    change Centre M A D C at m
    exact h.complete free fin cx cy ad d.limit m.right.block m.cover
      ((cx.2 _ m.right.limit).mpr m.adjacent) ay dy
  obtain ⟨C,_,_,_,m⟩ := chooseCentre free fin d a ((contact free a.limit d.limit).mp ad) false
  change Centre M A D C at m
  exact h.complete free fin cx cy ad d.limit m.right.block m.cover
    ((cx.2 _ m.right.limit).mpr m.adjacent) ay dy

end RACatalog.S0N2.RA79.PageCover
