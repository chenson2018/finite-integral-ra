/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ContactTests
public import Solution.Theory.RA79.FiniteStaircase

/-! # Working with finite ends and arbitrary interior limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

/-- Both ends are finite and red directions have no staircase.
No choices of return centre are assumed. -/
structure StraightEnds {X : Type*} (M : code.Rep X) : Prop where
  finite : ∀ b, Blue b → Set.Finite {I : Vertex M | I.EndAt b}
  straight : ∀ x y d, ¬ Staircase M x y d

structure EndSetup {X : Type*} (M : code.Rep X) : Prop where
  finite : ∀ b, Blue b → Set.Finite {I : Vertex M | I.EndAt b}
  sample : ∀ {A B}, EndLimit M A 4 → EndLimit M B 3 → From M A B →
    ∀ first, ∃ C, Sampling M A B C first

variable {X : Type*} {M : code.Rep X} {b : ℕ} {A B : Vertex M}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
theorem EndSetup.ofFinite (fin : Set.Finite {P | Limit M P}) : EndSetup M := by
  refine ⟨fun _ _ ↦ ?_,fun a l adj first ↦
    sampledCentre free fin a l adj first⟩
  let := fin.fintype
  exact Set.toFinite _

namespace Vertex

/-- Only the indicated membership tests are needed for a finite argument. -/
def Observes (S : Set (Vertex M)) (A : Vertex M) (x : X) :=
  ∀ J ∈ S, J.val x ↔ A.Adj J

include free in
theorem observe {S : Set (Vertex M)} (small : S.Finite) (A : Vertex M) :
    Forces M A.val (Observes S A) := by
  classical
  let := small.fintype
  choose F t using fun j : ↥S ↦ A.property.contactTest free j.val.property
  refine ⟨Finset.univ.biUnion F,fun x o u J m ↦ ?_⟩
  let j : ↥S := ⟨J,m⟩
  have sub : F j ⊆ Finset.univ.biUnion F := fun _ n ↦ Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,n⟩
  exact t j x (fun n ↦ o (sub n)) (fun y n ↦ u y (sub n))

include free in
theorem privateAtFinite (blue : Blue b) (sm : Set.Finite {I : Vertex M | I.EndAt b})
    (ab : A.Adj B) :
    ∃ P : Vertex M, P.EndAt b ∧ A.Adj P ∧ ¬ B.Adj P := by
  classical
  obtain ⟨x,_,f,_⟩ := (observe free (sm.insert B) A).fromLimit A.property ∅
  obtain ⟨y,_,g,t⟩ := (observe free sm B).fromLimit B.property {x}
  have r := (t _ (by simp)).mp ((f B (by simp)).mpr ab)
  obtain ⟨P,p,u,v⟩ := privateEnd r blue
  let J : Vertex M := ⟨P,p.limit⟩
  exact ⟨J,p,(f J (.inr p)).mp u,mt (g J p).mpr v⟩

include free in
theorem privateAt (fin : EndSetup M) (blue : Blue b) (ab : A.Adj B) :
    ∃ P : Vertex M, P.EndAt b ∧ A.Adj P ∧ ¬ B.Adj P :=
  privateAtFinite free blue (fin.finite _ blue) ab

include free in
theorem atEnd (fin : EndSetup M) (blue : Blue b) (A : Vertex M) :
    ∃ P : Vertex M, P.EndAt b ∧ A.Adj P := by
  obtain ⟨x,_,f,_⟩ := (observe free (fin.finite _ blue) A).fromLimit A.property ∅
  obtain ⟨y,e,_⟩ := extreme M (.inl rfl) blue x ∅
  obtain ⟨P,p,u,_⟩ := privateEnd (M := M) (x := x) (y := y) (.inl e) blue
  exact ⟨⟨P,p.limit⟩,p,(f ⟨P,p.limit⟩ p).mp u⟩

end Vertex
end RACatalog.S0N2.RA79.PageCover
