/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base

/-!
# The refutation of $671_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨7, 0o323242030322420230234103220341022330410444440102211110, 0, 1, 3, 4, [], []⟩,
   ⟨7, 0o332224030223140320321402230314023230140211110104444410, 0, 1, 4, 3, [], []⟩,
   ⟨7, 0o213114020323140130324103230214013220410114140204414120, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o211314020332140130234101320241032320140114410304411430, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o223341020323410230324103230241033220410444440201111120, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o233114020321140330221403220314011230410111140204444120, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o211341020332140130231401320214032320140411110301444430, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o322114030123140210324102230341013230410114440204411120, 0, 1, 4, 4, [], []⟩,
   ⟨7, 0o332114030213410320321402130214013220410141140304144130, 0, 1, 4, 4, [], []⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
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
