/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndReturn
public import Solution.Theory.RA79.EndDiagram

/-! # The three supports of a return form a path under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {b d : ℕ}

/-- Suppose a cover admits samples in each of the three double
intersections. A blue pair across two of these intersections gives
a red path whose middle misses all three supports. -/
theorem triangleCover (cover : ∀ x, A.val x ∨ B.val x ∨ C.val x)
    (f : From M A.val (fun z ↦ B.val z ∧ C.val z))
    (g : From M B.val (fun z ↦ A.val z ∧ C.val z))
    (x y : X) (ax : A.val x) (cx : C.val x) (ay : A.val y) (by' : B.val y) :
    ¬ Blue (M.L x y) := by
  classical
  intro k
  have ne : x ≠ y := by rintro rfl; rw [M.L_self] at k; omega
  obtain ⟨p,i,j⟩ := redPath M (.inl rfl) ne (by omega)
  obtain ⟨q,u,v⟩ := redPath M (.inr rfl) ne (by omega)
  obtain ⟨a,_,⟨ba,ca⟩,s⟩ := f {x,y,p,q}
  obtain ⟨e,_,⟨_,ce⟩,t⟩ := g {y,a,p,q}
  obtain ⟨c,_,w⟩ := C.property {x,a,e,p,q}
  have xa := (s x (by simp)).mp ax
  have ya := (s y (by simp)).mp ay
  have ae := (t a (by simp)).mp ba
  have ye := (t y (by simp)).mp by'
  have xc := (w x (by simp)).mp cx
  have ac := (w a (by simp)).mp ca
  have ec := (w e (by simp)).mp ce
  have ya' := (cyc ya rfl ye ae).2.symm
  have xa' := (cyc xa rfl xc ac).2
  have code' := (cyc ae rfl ac ec).1
  have xc' := (cyc xa rfl xc ac).1
  have ex : ∃ z, M.L x z = M.L a e ∧ M.L z y = M.L a e ∧
      (A.val z ↔ Red (M.L z a)) ∧ (B.val z ↔ Red (M.L z e)) ∧
      (C.val z ↔ Red (M.L z c)) := by
    rcases ae with h|h
    · exact ⟨p,i.trans h.symm,j.trans h.symm,s _ (by simp),t _ (by simp),w _ (by simp)⟩
    exact ⟨q,u.trans h.symm,v.trans h.symm,s _ (by simp),t _ (by simp),w _ (by simp)⟩
  obtain ⟨z,xz,zy,az,bz,cz⟩ := ex
  have xc'' : M.L x c = M.L a e := by unfold Red at ae; omega
  have ey' : M.L e y = M.L a e := by
    have h := (cyc ya rfl ye ae).1
    have := rev ye rfl
    unfold Red at ae
    omega
  rcases cover z with h|h|h
  · have za := (cyc ae xz xa (az.mp h)).2
    exact sameRed M (az.mp h) (za.trans ya'.symm) (zy.symm ▸ ae)
  · exact sameRed M (zy.symm ▸ ae) (zy.trans ey'.symm) (bz.mp h)
  exact comparable M ae xz xc'' (cz.mp h)

namespace EndReturn
variable (m : EndReturn A B C b d)
include m

theorem noThree (x : X) (ax : A.val x) (bx : B.val x) (cx : C.val x) : False := by
  classical
  obtain ⟨G,s,t⟩ := noTripleContact M {x}
  obtain ⟨l,_,h,_,w,_,p,q,r,f,g,k⟩ := m.sample G
  have v := Finset.mem_singleton_self x
  have a := (f x (s v)).1.mp ax
  have u := (g x (s v)).1.mp bx
  have c := (k x (s v)).mp cx
  have e : Red (M.L l h) := p.symm ▸ m.red
  rcases m.blue with rfl|rfl
  · exact t l h w ⟨e,q,r,fun y i ↦ (f y i).2,fun y i ↦ (g y i).2⟩ x v a u c
  exact t h l w ⟨reverseRed M e,flip M (.inr rfl) r,flip M (.inr rfl) q,
    fun y i ↦ (g y i).2,fun y i ↦ (f y i).2⟩ x v u a c

theorem two (all : EndReflection M) (ab : A.Adj B) : ¬ (C.Adj A ∧ C.Adj B) := by
  classical
  rintro ⟨ca,cb⟩
  have ba := (m.symm all).mp ab
  have left := (From.forceEnd ba all (br m.blue)).pair (From.forceEnd ca all (br m.blue))
  have right := (From.forceEnd ab all m.blue).pair (From.forceEnd cb all m.blue)
  have f := (left.sample m.leftEnd).fromSupport
  have g := (right.sample m.rightEnd).fromSupport
  obtain ⟨E,e⟩ := right
  obtain ⟨x,_,p,_⟩ := f ∅
  obtain ⟨y,_,q,_⟩ := g ∅
  obtain ⟨F,s⟩ := (all.testAt (br m.blue) m.leftEnd (Q := C.val)
    (fun r ↦ all.shared r ⟨y,q⟩)).both
      (all.testAt m.blue m.rightEnd (Q := C.val) (fun r ↦ all.shared r ⟨x,p⟩))
  obtain ⟨_,_,h,o,w,u,_,q,_,_,i,j⟩ := m.sample (E ∪ F)
  obtain ⟨ah,ch⟩ := e h (fun z ↦ o (by simp [z])) (fun x z ↦ i x (by simp [z]))
  obtain ⟨aw,bw⟩ := s w (fun z ↦ u (by simp [z])) (fun x z ↦ j x (by simp [z]))
  exact triangleCover (A := A) (B := B) (C := C) m.cover f g h w ah ch (aw.mpr ca) (bw.mpr cb)
    (q.symm ▸ m.blue)

theorem atLeastOne : C.Adj A ∨ C.Adj B := by
  by_contra! bad
  obtain ⟨w,_,⟨a,c⟩,_⟩ :=
    ((forcesNotOfNotFrom bad.1).both ((forcesNotOfNotFrom bad.2).both
      (forcesNotOfNotFrom (noSelf C)))).fromLimit C.property ∅
  exact (m.cover w).elim a (fun h ↦ h.elim c.1 c.2)

theorem path (all : EndAgreement M) : TwoRedPairs (A.Adj B) (C.Adj B) (C.Adj A) := by
  by_cases h : A.Adj B
  · have := m.two all.reflect h
    have := m.atLeastOne
    unfold TwoRedPairs
    tauto
  have := m.contacts all h
  unfold TwoRedPairs
  tauto

end EndReturn
end RACatalog.S0N2.RA79.PageCover.Vertex
