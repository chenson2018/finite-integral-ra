/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndBend
public import Solution.Theory.RA79.EndChord
public import Solution.Theory.RA79.EndLast

/-! # The end contacts missed by the bend of a path -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D E H P Q R S T : Vertex M} {b : ℕ}

theorem InternalAt.noReverse {x y : X} (i : A.InternalAt 1 x) (cx : C.val x)
    (ca : Forces M C.val A.val)
    (j : C.InternalAt 1 y) (ay : A.val y) : False := by
  classical
  obtain ⟨F,f⟩ := i.chordRight cx ca ay j.1
  obtain ⟨cy,p,cp,yp⟩ := j
  obtain ⟨c,o,t⟩ := C.property (insert p F)
  have yc := f c (fun m ↦ o (by simp [m])) (fun z m ↦ t z (by simp [m]))
  exact comparable M (.inl rfl) yp yc ((t p (by simp)).mp cp)

namespace EndReturn
variable (m : EndReturn A B P b 1) (n : EndReturn B C Q (7 - b) 1)
    (all : SeparatedEnds M)
include m n all

theorem secondEdge : A.Adj C :=
  m.reverse.chord n all

theorem witness : ∃ z, A.InternalAt 1 z ∧ C.val z := by
  obtain ⟨_,_,p,_,z,_,zp,ap,_,_,az,cz,_⟩ := m.bend n all ∅
  exact ⟨z,⟨az,p,ap,zp⟩,cz⟩

variable (s : EndReturn C D R b 1) (t : EndReturn D E S (7 - b) 1)
include s t

/-- The bend avoids the third and fourth vertices after the initial one. -/
theorem skip {v z : X} (dv : D.val v) (vz : M.L v z = 1)
    (i : A.InternalAt 1 z) (cz : C.val z) : ¬ D.val z ∧ ¬ E.val z := by
  classical
  constructor
  · intro dz
    obtain ⟨c,_,d,_,_,_,q,_,_,f,g,_⟩ := s.sample {v,z}
    have zc := (f z (by simp)).1.mp cz
    have zd := (g z (by simp)).1.mp dz
    have vd := (g v (by simp)).1.mp dv
    have l := rev (.inl rfl) (redTriangle M vz vd zd).1
    have h := (redTriangle M q (reverseRed M zc) (reverseRed M zd)).1
    omega
  intro ez
  have ac := m.secondEdge n all
  have ce := s.secondEdge t all
  obtain ⟨u,j,eu⟩ := s.witness t all
  obtain ⟨F,f⟩ := i.chordTest cz
  obtain ⟨G,g⟩ := j.chordTest eu
  obtain ⟨a,_,c,_,e,_,p,q,r,l,h,_⟩ := sampleThreeEnds all (br m.blue)
    m.leftEnd s.leftEnd t.rightEnd ac ce (insert z (F ∪ G))
  have ca := f a c (fun x v ↦ p x (by simp [v])) (fun x v ↦ q x (by simp [v])) l
  have ec := g c e (fun x v ↦ q x (by simp [v])) (fun x v ↦ r x (by simp [v])) h
  have za := (p z (by simp)).mp i.1
  have zc := (q z (by simp)).mp cz
  have ze := (r z (by simp)).mp ez
  exact comparable M (.inl rfl) ca (redTriangle M ec (reverseRed M ze) (reverseRed M zc)).1
    (reverseRed M za)

end EndReturn
end RACatalog.S0N2.RA79.PageCover.Vertex
