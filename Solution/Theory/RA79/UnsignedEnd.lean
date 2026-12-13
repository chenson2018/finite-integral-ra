/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Deletion
public import Solution.Theory.RA79.EndColumns
public import Solution.Theory.RA79.ReciprocalEnd
public import Solution.Theory.RA79.Returns

/-! # Realizing either red sign at a blue end -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
namespace UnsignedEnd
noncomputable section
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

theorem extremeProbe (k : Blue b) (r : Red a) (x : X) :
    ∃ p : Probe M, Far p b ∧ EndColumn.col p x = a := by
  choose f sign largeAt using extreme M r k x
  let p : Probe M := ⟨f⟩
  refine ⟨p,fun F ↦ (large F).mono fun i h y m ↦ largeAt i y (h m),?_⟩
  obtain ⟨j,e⟩ := (EndColumn.read p x).exists
  exact e.symm.trans (sign j)

end
end UnsignedEnd
end RACatalog.S0N2.RA79
