/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonTable
public import Solution.Theory.RA79.HexagonWitness
public import Solution.Theory.RA79.HexagonAllowed

/-! # Excluding induced six-cycles -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

theorem Hexagon.impossible {H L : Fin 3 → Ultrafilter X} (c : Hexagon M b H L)
    (k : Blue b) : False := by
  obtain ⟨a,d,u,r,F,t⟩ := c.normalized k
  exact Hexagon.Frame.impossible u r (F := F) (Hexagon.Frame.allowed u r t
    (t.cover u r) (t.table u r) (t.separateExt u r))

namespace CrossingGraph

theorem no_six (M : code.Rep X) (k : Blue b) : ¬ HasSix M b := by
  intro six
  obtain ⟨H,L,c⟩ := six.hexagon k
  exact c.impossible k

end CrossingGraph
end RACatalog.S0N2.RA79.PairSamples
