/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndAlternation
public import Solution.Theory.RA79.ExtremeHalfGraph

/-! # Either a rooted extension or the second support can be sampled at an end -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover PageCover.Vertex
variable {X : Type*} {M : code.Rep X}

theorem PageCover.Vertex.Centred.contradiction {I J A : Vertex M} {b : ℕ}
    (p : Centred I J A b) (h : EndReflection M) : False := by
  obtain ⟨G⟩ := endDiagram h I
  have m : Motion G (G.label I J) b I J A := ⟨p,p.i,p.j,p.edge,rfl⟩
  exact m.impossible h

theorem PageCover.EndReflection.separate (h : EndReflection M)
    {A B : Vertex M} {b : ℕ} (k : Blue b) (a : A.EndAt (7 - b)) (e : B.EndAt b) :
    ¬ A.Adj B := by
  intro ab
  obtain ⟨C,d,r,m|m⟩ := ab.chooseCentre h k a e
  · exact Centred.contradiction (show Centred A B C b from ⟨m,d,r⟩) h
  exact Centred.contradiction (show Centred B A C (7 - b) from ⟨m,_,r.reverse⟩) h

/-- A red half-graph with its second chain sampled at an end.
The first chain can be sampled inside that end and the second
chain can be sampled outside the first support. -/
def LaterExtreme (M : code.Rep X) :=
  ∃ (A B : X → Prop) (b : ℕ), Blue b ∧ From M A B ∧ EndFrom M B (fun x ↦ ¬ A x) b

theorem not_endReflection [Nonempty X] (M : code.Rep X) : ¬ EndReflection M := by
  intro h
  have nr := h.localRule.resolve_left (not_endAgreement M)
  obtain ⟨A,B,b,k,⟨x,y⟩|⟨x,y⟩⟩ := forcedExtremeAsymmetry M
  · let I : Vertex M := ⟨A,x.fromSupport.limit⟩
    have i : I.EndAt b := by
      intro F
      obtain ⟨z,o,_,t,u⟩ := x F
      exact ⟨z,o,fun w l ↦ ⟨t w l,u w l⟩⟩
    have v : I.EndAt (7 - (7 - b)) := by rwa [bd k]
    have p : EndFrom M I.val B (7 - (7 - b)) := by rwa [bd k]
    obtain ⟨J,_,_,m,u,_⟩ := acrossOfAsymmetry (noOpposite (.inr h))
      (fun h ↦ nr h.single) (br k) p y
    exact h.separate (br k) v m.rightEnd (u.sample v).fromSupport
  obtain ⟨F,f⟩ := x.forceEnd h k
  obtain ⟨z,o,n,t,u⟩ := y F
  exact n (f z o fun w l ↦ ⟨t w l,u w l⟩)

theorem forcedLater [Nonempty X] (M : code.Rep X) (nr : ¬ RootInExtension M) :
    LaterExtreme M := by
  by_contra no
  apply not_endReflection M
  refine ⟨?_,.inr nr⟩
  intro A B b a k
  exact endForcesOfNoMiss (fun h ↦ no ⟨A,B,b,k,a,h⟩)

theorem catalogRootOrLater {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    RootInExtension R ∨ LaterExtreme R := by
  let : Nonempty X := ⟨root⟩
  exact or_iff_not_imp_left.mpr (forcedLater _)

end RACatalog.S0N2.RA79
