/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonConstraints
public import Solution.Theory.RA79.HexagonProfiles
public import Solution.Theory.RA79.ClauseRules
import Mathlib.Tactic.FinCases

/-!
# Clauses for projecting ordinary profiles

A signed label has one bit per coordinate. Negating a projected row
gives a clause whose twenty arguments assert agreement on these bits.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d v w : ℕ} {F : Frame M b d}

def label (b d : ℕ) : Fin 4 → ℕ := ![d,3-d,b,7-b]

theorem wrongHigh (k : Blue b) (F : Frame M b d) (x : X) (i : Fin 8)
    (h : side b i = b) : F.Has x i (7 - b) → False := by
  intro u
  exact Rules.neqB k (((u.colour.resolve_left fun r ↦ rb r (br k) rfl).trans h).symm)

theorem wrongLow (k : Blue b) (F : Frame M b d) (x : X) (i : Fin 8)
    (h : side b i = 7 - b) : F.Has x i b → False := by
  intro u
  exact Rules.neqB k ((u.colour.resolve_left fun r ↦ rb r k rfl).trans h)

theorem noExternalClause
    (separateExt : ∀ (x : X) P Q, P ∈ F.cell 6 → Q ∈ F.cell 7 →
      Red (first M (pure x) P) → Red (first M (pure x) Q) → False)
    (x : X) (r : Red v) (s : Red w) : F.Has x 6 v → F.Has x 7 w → False :=
  fun u z ↦ noExternal separateExt u z r s

def bit (F : Frame M b d) (x : X) (t : Fin 18) (i : Fin 5) (a : Fin 4) :=
  let p := F.Has x (Fin.castLE (by decide) i) (label b d a)
  if profile t i a then p else ¬p

theorem denyRow {x : X}
    (denied : ¬ ∃ t : Fin 18, ∀ i : Fin 5, ∀ a : Fin 4,
      F.Has x (Fin.castLE (by decide) i) (label b d a) ↔ profile t i a)
    (t : Fin 18) :
    F.bit x t 0 0 → F.bit x t 0 1 → F.bit x t 0 2 → F.bit x t 0 3 →
    F.bit x t 1 0 → F.bit x t 1 1 → F.bit x t 1 2 → F.bit x t 1 3 →
    F.bit x t 2 0 → F.bit x t 2 1 → F.bit x t 2 2 → F.bit x t 2 3 →
    F.bit x t 3 0 → F.bit x t 3 1 → F.bit x t 3 2 → F.bit x t 3 3 →
    F.bit x t 4 0 → F.bit x t 4 1 → F.bit x t 4 2 → F.bit x t 4 3 → False := by
  intro h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33 h40 h41 h42 h43
  apply denied
  refine ⟨t,?_⟩
  intro i a
  have h : F.bit x t i a := by fin_cases i <;> fin_cases a <;> assumption
  unfold bit at h
  split at h
  · exact iff_of_true h (by assumption)
  exact iff_of_false h (by assumption)

end RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
