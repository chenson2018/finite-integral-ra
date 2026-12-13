/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Conditional
public import Solution.Theory.RA79.DirectedRules
public import Mathlib.Data.Fin.VecNotation

/-!
# Ordinary rows for a directed ten-cycle

Three lists of probes record the five rows. An ordinary point receives a
type by the two signed comparisons and the four separator marks below.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ}

def PentagonLabels (M : code.Rep X) (b d : ℕ) :=
  ∃ H S T : Fin 5 → Ultrafilter X, ∀ x : X, ∃ i : Fin 5,
    first M (pure x) (H (i + 1)) = 3 - d ∧ first M (pure x) (H (i + 2)) = d ∧
    first M (pure x) (S i) = b ∧ first M (pure x) (T i) = b ∧
    first M (pure x) (S (i + 1)) = 7 - b ∧ first M (pure x) (T (i + 2)) = 7 - b

theorem DirectedPattern.target (M : code.Rep X) (x : X) (k : Blue b) (r : Red d) :
    ∃ Q, AtEnd M b Q ∧ first M (pure x) Q = d := by
  obtain ⟨P,f,e⟩ := UnsignedEnd.extremeProbe (M := M) k r x
  exact ⟨(PageCover.Probe.U X).map P.val,fun F ↦ f F,
    firstPureOfEventually ((EndColumn.read P x).mono fun _ t ↦ t.trans e)⟩

theorem DirectedPattern.implies {a b : Prop} (t : a → b) : a → ¬b → False :=
  fun h n ↦ n (t h)

end RACatalog.S0N2.RA79.PairSamples
