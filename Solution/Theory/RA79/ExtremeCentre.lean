/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeDirections

/-! # Local centres at pairs of opposite ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : Vertex M} {b d : ℕ}

theorem EndReturn.noBoth (m : EndReturn A B C b d) (nr : ¬ ManyRootExtension M)
    (ab : AcrossEnds A B b) (ac : EndForces M A.val C.val (7 - b))
    (bc : EndForces M B.val C.val b) : False := by
  classical
  have f := ((ab.1.pair ac).sample m.leftEnd).fromSupport
  have g := ((ab.2.pair bc).sample m.rightEnd).fromSupport
  have ca := (ac.sample m.leftEnd).fromSupport.forcesOfOften nr g.often
  have cb := (bc.sample m.rightEnd).fromSupport.forcesOfOften nr f.often
  obtain ⟨E,e⟩ := ab.2.pair bc
  obtain ⟨F,s⟩ := ca.both cb
  obtain ⟨_,_,h,o,w,u,_,q,_,_,i,j⟩ := m.sample (E ∪ F)
  obtain ⟨ah,ch⟩ := e h (fun z ↦ o (by simp [z])) (fun x z ↦ i x (by simp [z]))
  obtain ⟨aw,bw⟩ := s w (fun z ↦ u (by simp [z])) (fun x z ↦ j x (by simp [z]))
  exact triangleCover (A := A) (B := B) (C := C) m.cover f g h w ah ch aw bw
    (q.symm ▸ m.blue)

theorem EndReturn.oneSide (m : EndReturn A B C b d) (nm : ¬ MixedHalf M) :
    EndForces M A.val C.val (7 - b) ∨ EndForces M B.val C.val b := by
  by_cases x : EndFrom M A.val (fun z ↦ ¬ C.val z) (7 - b)
  · exact .inr (endForcesOfNoMiss fun y ↦ nm (m.mixedOfMiss x y))
  exact .inl (endForcesOfNoMiss x)

/-- The central end reflects every outgoing extreme contact.
The two leaves cannot even have ordinary contact. -/
theorem EndReturn.localCentre (m : EndReturn A B C b d) (nr : ¬ ManyRootExtension M)
    (ab : AcrossEnds A B b) (bc : EndForces M B.val C.val b) :
    Centred B A C (7 - b) ∧ ReflectsAt M B.val b ∧ ¬ A.Adj C ∧ ¬ C.Adj A := by
  have f := ((ab.2.pair bc).sample m.rightEnd).fromSupport
  have ca : ¬ C.Adj A := by
    intro h
    obtain ⟨E,e⟩ := From.forcesOfOften h nr f.often.symm
    exact m.noBoth nr ab ⟨E,fun z o t ↦ e z o fun u i ↦ (t u i).1⟩ bc
  have ac : ¬ A.Adj C :=
    fun h ↦ ca ((From.forcesOfOften h nr f.often).fromLimit C.property)
  have l := f.meetTest (forcesNotOfNotFrom (noSelf B))
  have r := (ab.1.sample m.leftEnd).fromSupport.meetTest
    ((forcesNotOfNotFrom (noSelf A)).both (forcesNotOfNotFrom ac))
  have t := ((forcesNotOfNotFrom ca).both (forcesNotOfNotFrom (noSelf C))).fromLimit C.property
  refine ⟨⟨⟨⟨m.reverse.cover,?_,r,?_⟩,m.reverse.holes,m.reverse.noThree,
    fun _ _ ↦ m.reverse.order⟩,_,m.reverse⟩,
    reflectsOfCover nr m.reverse.cover A.property C.property ab.2 bc,ac,ca⟩
  · intro F
    obtain ⟨z,o,⟨p,q⟩,u⟩ := l F
    exact ⟨z,o,⟨q,p⟩,u⟩
  intro F
  obtain ⟨z,o,⟨p,q⟩,u⟩ := t F
  exact ⟨z,o,⟨(m.reverse.cover z).resolve_right (not_or.mpr ⟨p,q⟩),p,q⟩,u⟩

theorem EndReturn.asymmetricLeaf (m : EndReturn A B C b d) (nr : ¬ ManyRootExtension M)
    (nm : ¬ MixedHalf M) (ab : AcrossEnds A B b) {Q : X → Prop}
    (x : EndFrom M A.val Q (7 - b)) (y : From M Q (fun z ↦ ¬ A.val z)) :
    Centred B A C (7 - b) ∧ ReflectsAt M B.val b ∧ ¬ A.Adj C ∧ ¬ C.Adj A ∧
    From M Q (fun z ↦ ¬ A.val z ∧ ¬ B.val z ∧ C.val z) := by
  have bc := (m.oneSide nm).resolve_left fun ac ↦ by
    obtain ⟨E,e⟩ := reflectsOfCover nr m.cover B.property C.property ab.1 ac x
    obtain ⟨z,o,n,t⟩ := y E
    exact n (e z o t)
  obtain ⟨u,v,w,t⟩ := m.localCentre nr ab bc
  have no : ¬ From M Q (fun z ↦ ¬ A.val z ∧ B.val z) :=
    fun h ↦ nr (manySuccessors (x.meet ab.1).fromSupport h B.property)
  refine ⟨u,v,w,t,fun F ↦ ?_⟩
  obtain ⟨z,o,⟨a,p⟩,r⟩ := y.meetTest (forcesNotOfNotFrom no) F
  have j : ¬ B.val z := fun h ↦ p ⟨a,h⟩
  exact ⟨z,o,⟨a,j,((m.cover z).resolve_left a).resolve_left j⟩,r⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
