/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MotionImpossible

/-! # A half-graph with a chain running against the blue cross label -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover PageCover.Vertex
variable {X : Type*} [Nonempty X] (M : code.Rep X)

theorem not_endAgreement : ¬ EndAgreement M := by
  intro all
  obtain ⟨I,J,A,b,d,r,m,_⟩ := centreOfAgreement all
  obtain ⟨G⟩ := endDiagram all.reflect I
  have p : Centred I J A b := ⟨m,d,r⟩
  have h : Motion G (G.label I J) b I J A := ⟨p,p.i,p.j,p.edge,rfl⟩
  exact h.impossible all.reflect

theorem not_allAligned : ¬ AllAligned M :=
  fun h ↦ not_endAgreement M (agreementOfAlignment h)

theorem forcedNonaligned :
    ∃ (x y : ℕ → X) (a b c d : ℕ), OrderedHalfGraph M x y a b c d ∧
      (c ≠ b ∨ d ≠ b) := by
  have h := not_allAligned M
  unfold AllAligned at h
  push Not at h
  obtain ⟨x,y,a,b,c,d,o,u⟩ := h
  exact ⟨x,y,a,b,c,d,o,by tauto⟩

omit [Nonempty X] in
theorem catalogNonaligned {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    ∃ (x y : ℕ → X) (a b c d : ℕ),
      OrderedHalfGraph (sound.repOfNetwork sat) x y a b c d ∧ (c ≠ b ∨ d ≠ b) := by
  let : Nonempty X := ⟨root⟩
  exact forcedNonaligned _

end RACatalog.S0N2.RA79
