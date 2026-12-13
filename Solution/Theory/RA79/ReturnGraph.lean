/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteDiagram
public import Solution.Theory.RA79.EndLinksOpen

/-! # The graph constraints from returns with prescribed centre -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D U V : Vertex M} {b : ℕ}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : EndSetup M)

structure Mid (A B C : Vertex M) (b : ℕ) : Prop where
  centre : Centre M A.val B.val C.val
  holes : Holes M A.val C.val
  noThree : ∀ x, A.val x → B.val x → ¬ C.val x
  order : ∀ u y, ¬ B.val u → ¬ C.val u → ¬ A.val y → ¬ C.val y → M.L y u ≠ b

include free fin in
theorem middleAt (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b) (ab : A.Adj B) :
    ∃ C, Mid A B C b := by
  rcases blue with rfl|rfl
  · obtain ⟨C,_,n,o,h,c⟩ := fin.sample a l ab true
    change Centre M A.val B.val C at c
    exact ⟨⟨C,c.right.limit⟩,c,h,n,o⟩
  obtain ⟨C,_,n,o,h,c⟩ := fin.sample l a (ab.symm free) false
  change Centre M A.val B.val C at c
  exact ⟨⟨C,c.right.limit⟩,c,h,fun x u v ↦ n x v u,
    fun x y p q r s e ↦ o y x r s p q (flip M (.inr rfl) e)⟩

theorem Mid.left (m : Mid A B C b) : A.Adj B := m.centre.first
theorem Mid.right (m : Mid A B C b) : A.Adj C := m.centre.adjacent

include free in
theorem Mid.covers (m : Mid A B C b) (u : ¬ D.Adj A) (v : ¬ D.Adj B) : D.Adj C := by
  classical
  obtain ⟨x,_,h,_⟩ :=
    (observe free (Set.toFinite ({A,B,C} : Set (Vertex M))) D).fromLimit D.property ∅
  exact (h C (by simp)).mp (((m.centre.cover x).resolve_left
    (mt (h A (by simp)).mp u)).resolve_left (mt (h B (by simp)).mp v))

include free in
theorem Mid.misses (m : Mid A B C b) (u : D.Adj A) (v : D.Adj B) : ¬ D.Adj C := by
  classical
  obtain ⟨x,_,h,_⟩ :=
    (observe free (Set.toFinite ({A,B,C} : Set (Vertex M))) D).fromLimit D.property ∅
  exact mt (h C (by simp)).mpr (m.noThree x ((h A (by simp)).mpr u)
    ((h B (by simp)).mpr v))

include free in
theorem Mid.disjoint {b'} (m : Mid A B C b) (n : Mid A U V b') :
    ¬ C.Adj U ∧ ¬ C.Adj V :=
  ⟨m.holes.excludeOfFree free A.property C.property (m.right.symm free)
    n.left U.property n.right V.property n.centre.cover,
   m.holes.excludeOfFree free A.property C.property (m.right.symm free)
    n.right V.property n.left U.property (fun x ↦ by have := n.centre.cover x; tauto)⟩

include free in
theorem Mid.sameEnd (m : Mid A B C b) (blue : Blue b)
    (d : D.EndAt (7 - b)) (n : ¬ D.Adj A) : D.Adj C := by
  classical
  by_contra bad
  obtain ⟨u,_,k,_⟩ :=
    (observe free (Set.toFinite ({B,C,D} : Set (Vertex M))) C).fromLimit C.property ∅
  obtain ⟨F,t⟩ := observe free (Set.toFinite ({A,C} : Set (Vertex M))) D
  obtain ⟨y,o,e⟩ := d (insert u F)
  have h := t y (fun r ↦ o (Finset.mem_insert_of_mem r))
    (fun x r ↦ (e x (Finset.mem_insert_of_mem r)).1)
  have miss := mt (k D (by simp)).mp (fun z : C.Adj D ↦ bad (z.symm free))
  obtain ⟨p,q⟩ := e u (by simp)
  exact m.order u y (mt (k B (by simp)).mp (m.disjoint free m).1)
    (mt (k C (by simp)).mp (irreflexive free C)) (mt (h A (by simp)).mp n)
    (mt (h C (by simp)).mp bad)
    ((flip M (br blue) (q.resolve_left (mt p.mpr miss))).trans (bd blue))

include free fin in
theorem triangle (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b) (ab : A.Adj B) :
    ∃ C, C.EndAt b ∧ A.Adj C ∧ B.Adj C := by
  obtain ⟨C,c,u,v⟩ := EndSetup.linkTriangle free fin blue a l ab
  exact ⟨⟨C,c.limit⟩,c,u,v⟩

include free fin in
theorem pair (blue : Blue b) (a : A.EndAt (7 - b)) :
    ∃ B C, B.EndAt b ∧ C.EndAt b ∧ A.Adj B ∧ A.Adj C ∧ B.Adj C := by
  obtain ⟨B,p,h⟩ := atEnd free fin blue A
  obtain ⟨C,c,u,v⟩ := triangle (B := B) free fin blue a p h
  exact ⟨B,C,p,c,h,u,v⟩

namespace Diagram
variable (G : Diagram M)

include free fin in
theorem opposite (blue : Blue b) (a : A.EndAt (7 - b)) (l : B.EndAt b) (d : C.EndAt b)
    (u : A.Adj B) (v : A.Adj C) (n : ¬ B.Adj C) : G.arrow A B ↔ G.arrow A C := by
  obtain ⟨p,⟨U,s,r,h⟩,⟨V,t,w,k⟩,e⟩ := EndSetup.bipartiteLink free fin blue a
  have eq := mt (e B.val C.val l u d v).mpr n
  have aux {D : Vertex M} (m : B.Adj D) (q : C.Adj D) (z : A.Adj D) :=
    (G.cycSign u z m).trans (G.cycSign v z q).symm
  by_cases m : B.val p
  · exact aux (D := ⟨V,t.limit⟩) ((e _ _ l u t w).mpr (by tauto))
      ((e _ _ d v t w).mpr (by tauto)) w
  exact aux (D := ⟨U,s.limit⟩) ((e _ _ l u s r).mpr (by tauto))
    ((e _ _ d v s r).mpr (by tauto)) r

/-- If two points in the middle support are adjacent, the sign
between them agrees with the sign to the other leaf, provided the
latter edge belongs to a triangle. -/
theorem transfer (m : Mid A B C b) (u : U.Adj B) (v : U.Adj C) (w : V.Adj C)
    (e : U.Adj V) (r : U.Adj D) (s : D.Adj B) : G.arrow U B ↔ G.arrow U V := by
  classical
  obtain ⟨f,c,ext,h⟩ := G.sample {A,B,C,U,V,D}
  have bu := (c U (by simp) B (by simp)).mpr u
  have cu := (c U (by simp) C (by simp)).mpr v
  have cv := (c V (by simp) C (by simp)).mpr w
  have bd' := (c D (by simp) B (by simp)).mpr s
  have l := (G.red _ _).mp e
  have k := (G.red _ _).mp r
  rw [← h U (by simp) V (by simp)] at l
  rw [← h U (by simp) D (by simp)] at k
  obtain ⟨p,ap,t⟩ := ext U (by simp) A (by simp) _ (rr l)
  have same (P : X → Prop) (h : Block M P) (i : P (f U)) (j : P p)
      (z : X) (o : P z) (q : Red (M.L (f U) z)) :
      M.L (f U) z = M.L (f U) p := by
    obtain ⟨d,rd,n⟩ := h _ i
    have a := n _ j
    have b' := n _ o
    unfold Red at rd l q
    omega
  rcases (m.centre.cover p).resolve_left ap with j|j
  · have eq := (same _ m.centre.left.block bu j _ bd' k).trans t
    have ac := G.cycSign r u s
    unfold arrow at *
    rw [← h U (by simp) V (by simp)]
    rw [← h U (by simp) D (by simp)] at ac
    unfold Red at l
    omega
  unfold arrow
  rw [← h U (by simp) V (by simp),← h U (by simp) B (by simp)]
  have eq := (same _ m.centre.right.block cu j _ cv l).trans t
  unfold Red at l
  omega

end Diagram
end RACatalog.S0N2.RA79.PageCover.Vertex
