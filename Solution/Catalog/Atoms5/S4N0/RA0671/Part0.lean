/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base

/-!
# The refutation of $671_{3013}$, part 0
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 0. -/
def lemmas0 : List CycleCode.ChunkLemma :=
  [⟨6, 0o323420030324200230341003230410044440100221110, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o233420020334100330241003320410044440100211110, 0, 1, 3, 4, [], []⟩,
   ⟨6, 0o233140020334100330241003320410014440200411120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o233140020334100330241003320410014440300411130, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o223140020321400230241003220410011440300441130, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o322140030221400220341002230410011440200441120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o233140020331400330241003320410011440200441120, 0, 1, 4, 4, [], []⟩,
   ⟨6, 0o223140020321400230241003220410011440200441120, 0, 1, 4, 4, [], []⟩]

/-- The networks of the lemmas of part 0 are well formed and occur in no representation. -/
theorem dead0 : ∀ p ∈ lemmas0.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [])
    (refs :=
      [])
    (imports :=
      [])
    (CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
