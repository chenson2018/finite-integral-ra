/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndCentres

/-! # Local contact tests when opposite ends miss one another -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {P Q : X → Prop} {b c : ℕ}

theorem Forces.atEnd (h : Forces M P Q) (b : ℕ) : EndForces M P Q b := by
  obtain ⟨F,f⟩ := h
  exact ⟨F,fun z o t ↦ f z o fun x m ↦ (t x m).1⟩

theorem endAvoid (n : ¬ EndFrom M P Q b) : EndForces M P (fun x ↦ ¬ Q x) b := by
  apply endForcesOfNoMiss
  simpa using n

namespace Vertex
variable {A B C D H : Vertex M} {d : ℕ}

/-- Contact from an extreme sample has an ordinary reverse test.
No converse is assumed except at supports with arbitrarily many shared points. -/
structure SeparatedEnds (M : code.Rep X) : Prop where
  back : ∀ {b P}, Blue b → ReflectsAt M P b
  shared : ∀ {P Q b}, Blue b → EndLimit M Q b → From M P Q → SharedOften P Q → EndForces M Q P b
  miss : ∀ {b} {A B : Vertex M}, Blue b → A.EndAt (7 - b) → B.EndAt b →
    ¬ EndFrom M B.val A.val b

namespace EndReturn
variable (m : EndReturn A B C b d) (all : SeparatedEnds M)
include m all

theorem intoMiddle : EndForces M B.val C.val b := by
  classical
  obtain ⟨E,e⟩ := (endAvoid (all.miss m.blue m.leftEnd m.rightEnd)).pair
    ((forcesNotOfNotFrom (noSelf B)).atEnd b)
  refine ⟨E,fun z o t ↦ ?_⟩
  obtain ⟨u,v⟩ := e z o t
  exact ((m.cover z).resolve_left u).resolve_left v

theorem fromMiddle : Forces M C.val B.val :=
  all.back m.blue ((m.intoMiddle all).sample m.rightEnd)

theorem internal : EndInside A C (7 - b) d := by
  classical
  obtain ⟨F,f⟩ := m.reverse.intoMiddle all
  obtain ⟨G,g⟩ := m.intoMiddle all
  intro T
  obtain ⟨l,o,h,u,_,_,q,_,_,p,t,_⟩ := m.sample (T ∪ F ∪ G)
  have dl := f l (fun z ↦ o (by simp [z])) (fun x z ↦ p x (by simp [z]))
  have dh := g h (fun z ↦ u (by simp [z])) (fun x z ↦ t x (by simp [z]))
  exact ⟨l,fun z ↦ o (by simp [z]),⟨dl,h,dh,q⟩,fun x z ↦ (p x (by simp [z])).1,
    fun x z ↦ (p x (by simp [z])).2⟩

/-- Ordinary middle samples that hit an end also see the reverse
contact. If the end avoids the middle, its samples must hit one
of the two ends in the cover. That end supplies arbitrarily many shared points. -/
theorem middleTest (e : H.EndAt c) (k : Blue c) (ch : C.Adj H) :
    EndForces M H.val C.val c := by
  by_cases j : SharedOften C.val H.val
  · exact all.shared k e ch j
  apply endForcesOfNoMiss
  intro u
  have noA : ¬ EndFrom M H.val A.val c := by
    intro h
    apply j
    intro F
    obtain ⟨x,o,r,_⟩ :=
      (((all.back k h).atEnd _).pair (m.reverse.intoMiddle all)).sample m.leftEnd F
    exact ⟨x,o,r.2,r.1⟩
  have noB : ¬ EndFrom M H.val B.val c := by
    intro h
    apply j
    intro F
    obtain ⟨x,o,r,_⟩ :=
      (((all.back k h).atEnd _).pair (m.intoMiddle all)).sample m.rightEnd F
    exact ⟨x,o,r.2,r.1⟩
  obtain ⟨v,_,⟨nv,na,nb⟩,_⟩ := u.meet ((endAvoid noA).pair (endAvoid noB)) ∅
  exact (m.cover v).elim na (fun s ↦ s.elim nb nv)

end EndReturn
namespace SeparatedEnds
variable (all : SeparatedEnds M)
include all

/-- Two ends of the same direction have ordinary reciprocal tests.
Use any return at the second end. If the first misses it, both must
land in the middle and the middle supplies arbitrarily many shared points. -/
theorem same (k : Blue b) (a : A.EndAt b) (h : H.EndAt b) (ah : A.Adj H) :
    Forces M H.val A.val := by
  by_cases t : EndFrom M A.val H.val b
  · exact all.back k t
  have p : H.EndAt (7 - (7 - b)) := by rwa [bd k]
  obtain ⟨D,_,q⟩ := p.jointEdge (br k) (.inl rfl)
  obtain ⟨V,w⟩ := q.complete (br k) (.inl rfl)
  have m := w.reverse
  rw [bd k] at m
  have f : EndFrom M A.val V.val b := by
    intro F
    obtain ⟨x,o,⟨u,v⟩,l,r⟩ := ((endAvoid (all.miss k m.leftEnd a)).pair
      (endAvoid t)).sample a F
    exact ⟨x,o,((m.cover x).resolve_left u).resolve_left v,l,r⟩
  have shared := ((all.back k f).both (m.fromMiddle all)).fromLimit V.property
  have t := all.back k ((all.shared k h ah shared.often).sample h)
  exact all.back k ((t.atEnd b).sample a)

theorem sameTest (k : Blue b) (a : A.EndAt b) (h : H.EndAt b) :
    Forces M A.val (fun x ↦ H.val x ↔ A.Adj H) := by
  by_cases t : A.Adj H
  · obtain ⟨F,f⟩ := all.same k h a ((all.same k a h t).fromLimit H.property)
    exact ⟨F,fun z o v ↦ iff_of_true (f z o v) t⟩
  obtain ⟨F,f⟩ := forcesNotOfNotFrom t
  exact ⟨F,fun z o v ↦ iff_of_false (f z o v) t⟩

end SeparatedEnds
end Vertex
end RACatalog.S0N2.RA79.PageCover
