/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathForest
public import Solution.Theory.RA79.DirectedCycles

/-!
# The only obstruction to acyclicity is a chordless six-cycle

Every chordless cycle of length at least eight would be directed.
In the absence of a chordless six-cycle the square test also applies.
Consequently the usual undirected graph is a forest.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Deletion
variable {X : Type*} {M : code.Rep X} {b n : ℕ}

theorem ChordlessPattern.noLong (k : Blue b) {p : Fin n → Ultrafilter X}
    (a : ChordlessPattern M b n p) : False := by
  obtain ⟨d,r,h⟩ := a.directed k
  exact h.noLong (jointSeparation M k) k r a.even a.size

namespace CrossingGraph

theorem Chordless.noLong (k : Blue b) {f : Fin n → Vertex M b}
    {g : Fin n → Vertex M (7 - b)} (c : Chordless f g) (size : 4 ≤ n) : False := by
  obtain ⟨p,t⟩ := c.pattern k size
  exact t.noLong k

theorem noRing (k : Blue b) (no : ¬ HasSix M b)
    {p : ℕ → Vertex M b ⊕ Vertex M (7 - b)} (a : Ring (graph M b) p n) : False := by
  obtain ⟨m,q,_,r,h⟩ := a.reduce
  obtain ⟨f,g,u,c⟩ := r.chordless h
  exact c.noLong k (u.notSmall k no c)

end CrossingGraph
end RACatalog.S0N2.RA79.PairSamples
