/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonTable
public import Solution.Theory.RA79.HexagonWitness
public import Solution.Theory.RA79.HexagonAllowed
public import Solution.Theory.RA79.PathTreeCount

/-!
# A representation forces a finite nonempty forest

A chordless six-cycle gives an oriented cycle with an external pair.
Reflecting if necessary fixes the table. The coordinates of an ordinary
point on five of its columns must give one of eighteen profiles, but no
comparison between two such profiles can satisfy the witness demands.
This rules out the last possible obstruction to acyclicity.
-/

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

theorem forest (M : code.Rep X) (k : Blue b) : (graph M b).IsAcyclic :=
  acyclic k (no_six M k)

/-- The two sides consist of classes of high and low probes, respectively.
Every component consisting of a single edge counts once, every larger
component twice. -/
theorem finite_forest [Nonempty X] (M : code.Rep X) (k : Blue b) :
    Finite (Node M b) ∧ Nonempty (Vertex M b) ∧ Nonempty (Vertex M (7 - b)) ∧
    (graph M b).IsAcyclic ∧
    Nat.card {c : Part M b // Single c} + 2 * Nat.card {c : Part M b // ¬ Single c} ≤ 6 :=
  ⟨node_finite M k,nonempty M k,nonempty M (br k),forest M k,
    component_count k (no_six M k)⟩

end CrossingGraph
end RACatalog.S0N2.RA79.PairSamples
