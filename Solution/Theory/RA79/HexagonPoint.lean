/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonChanges

/-!
# Signed targets at ordinary points

Retaining a choice at a principal ultrafilter gives the point itself
and a pair of columns carrying the required blue side and middle.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Filter Deletion

theorem target {X : Type*} (M : code.Rep X) {b d : ℕ} (x : X) (k : Blue b) (r : Red d) :
    ∃ U V L W : Ultrafilter X, Retained M (pure x) L W (pure x) U V b d [] := by
  obtain ⟨L,W,v⟩ := conditional (M := M) (pure x) k r
  have f : ∃ U V, Retained M (pure x) L W (pure x) U V b d [] := v.retain []
  obtain ⟨U,V,t⟩ := f
  exact ⟨U,V,L,W,t⟩

end RACatalog.S0N2.RA79.PairSamples.Hexagon
