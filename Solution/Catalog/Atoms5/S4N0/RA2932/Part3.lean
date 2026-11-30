/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2932.Base
public import Solution.Catalog.Atoms5.S4N0.RA2932.Part2

/-!
# The refutation of $2932_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2932

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨4, 0o231000020310000330200001120, 0, 1, 3, 3, [], []⟩,
   ⟨4, 0o213000020310000130200003120, 0, 1, 3, 3, [], []⟩,
   ⟨4, 0o344000030440000440100004410, 0, 1, 2, 3, [0o00000032104, 0o00000023104, 0o10100032140],
    [0, 1, 2]⟩,
   ⟨4, 0o233000020330000330200003320, 0, 1, 1, 3, [], []⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2)])
    (imports :=
      [(5, 0o344200030441000440130004410200021320), (5, 0o342400030424000440310002230200044120)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2932
