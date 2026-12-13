/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndPath

/-! # Choosing the centre of a mixed contact under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {b d : ℕ}

/-- The sign of the simultaneous edge is unrestricted at first.
One sign works on arbitrarily large tests. -/
theorem returnOfTest (test : EndForces M B.val A.val b) (k : Blue b)
    (a : A.EndAt (7 - b)) (e : B.EndAt b) : ∃ C d, EndReturn A B C b d := by
  classical
  by_cases p : JointEdge A B b 1
  · obtain ⟨C,m⟩ := p.complete k (.inl rfl)
    exact ⟨C,1,m⟩
  obtain ⟨F,f⟩ := not_forall.mp p
  have q : JointEdge A B b 2 := by
    intro G
    obtain ⟨h,u,ah,s,t⟩ := test.sample e (F ∪ G)
    obtain ⟨l,v,w⟩ := a (insert h (F ∪ G))
    have lh := reverseRed M ((w h (by simp)).1.mp ah)
    have r := lh.resolve_left fun z ↦ f ⟨l,fun i ↦ v (by simp [i]),h,fun i ↦ u (by simp [i]),
      z,fun x i ↦ w x (by simp [i]),fun x i ↦ ⟨s x (by simp [i]),t x (by simp [i])⟩⟩
    exact ⟨l,fun i ↦ v (by simp [i]),h,fun i ↦ u (by simp [i]),r,fun x i ↦ w x (by simp [i]),
      fun x i ↦ ⟨s x (by simp [i]),t x (by simp [i])⟩⟩
  obtain ⟨C,m⟩ := q.complete k (.inr rfl)
  exact ⟨C,2,m⟩

theorem Adj.endReturn (ab : A.Adj B) (all : EndReflection M) (k : Blue b)
    (a : A.EndAt (7 - b)) (e : B.EndAt b) : ∃ C d, EndReturn A B C b d :=
  returnOfTest (From.forceEnd ab all k) k a e

namespace EndReturn
variable (m : EndReturn A B C b d)
include m

theorem holes : Holes M A.val C.val := by
  intro F
  obtain ⟨l,o,_,_,w,u,_,_,r,p,_,s⟩ := m.sample F
  refine ⟨l,o,w,u,?_,fun x i ↦ (p x i).1,s⟩
  rw [flip M m.blue r]
  have := m.blue
  unfold Red
  omega

theorem interpolates : Interpolates A B C b := by
  classical
  intro x y bx cx ay cy F
  obtain ⟨l,_,h,_,w,o,_,hw,wl,p,q,s⟩ := m.sample (insert x (insert y F))
  obtain ⟨ax,t⟩ := q x (by simp)
  obtain ⟨by',v⟩ := p y (by simp)
  have xw := step M m.blue (t.resolve_left (mt ax.mpr bx)) hw (mt (s x (by simp)).mpr cx)
  have ly := (flip M (br m.blue) (v.resolve_left (mt by'.mpr ay))).trans (bd m.blue)
  have wy := step M m.blue wl ly (fun z ↦ cy ((s y (by simp)).mpr (reverseRed M z)))
  exact ⟨w,fun i ↦ o (by simp [i]),⟨xw,wy⟩,fun z i ↦ s z (by simp [i])⟩

theorem centred (all : EndReflection M) (ab : A.Adj B) (ca : C.Adj A) : Mid A B C b := by
  have cb : ¬ C.Adj B := fun h ↦ m.two all ab ⟨ca,h⟩
  have f := ((all.testEnds (br m.blue) A.val (br m.blue) m.leftEnd).pair
    ((From.forceEnd ((m.symm all).mp ab) all (br m.blue)).pair
      (From.forceEnd ca all (br m.blue)))).sample m.leftEnd
  obtain ⟨x,_,⟨_,bx,cx⟩,_⟩ := f ∅
  have g := ((From.forceEnd ab all m.blue).pair
    ((all.testEnds m.blue B.val m.blue m.rightEnd).pair
      (all.test m.blue (Q := C.val) (P := B.val)
        (fun h ↦ (all.shared h ⟨x,bx,cx⟩).fromLimit C.property)))).sample m.rightEnd
  have s := ((forcesNotOfNotFrom cb).both (forcesNotOfNotFrom (noSelf C))).fromLimit C.property
  refine ⟨⟨m.cover,?_,?_,?_⟩,m.holes,m.noThree,fun _ _ ↦ m.order⟩
  · intro F
    obtain ⟨l,o,⟨p,q,r⟩,t,_⟩ := f F
    exact ⟨l,o,⟨mt p.mp (noSelf A),q,r⟩,t⟩
  · intro F
    obtain ⟨h,o,⟨p,q,r⟩,t,_⟩ := g F
    exact ⟨h,o,⟨p,mt q.mp (noSelf B),mt r.mp cb⟩,t⟩
  intro F
  obtain ⟨w,o,⟨p,q⟩,t⟩ := s F
  exact ⟨w,o,⟨(m.cover w).resolve_right (not_or.mpr ⟨p,q⟩),p,q⟩,t⟩

theorem select (all : EndReflection M) (ab : A.Adj B) :
    Mid A B C b ∨ Mid B A C (7 - b) := by
  rcases m.atLeastOne with ca|cb
  · exact .inl (m.centred all ab ca)
  exact .inr (m.reverse.centred all ((m.symm all).mp ab) cb)

end EndReturn

theorem Adj.chooseCentre (ab : A.Adj B) (all : EndReflection M) (k : Blue b)
    (a : A.EndAt (7 - b)) (e : B.EndAt b) :
    ∃ C d, EndReturn A B C b d ∧ (Mid A B C b ∨ Mid B A C (7 - b)) := by
  obtain ⟨C,d,m⟩ := ab.endReturn all k a e
  exact ⟨C,d,m,m.select all ab⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
