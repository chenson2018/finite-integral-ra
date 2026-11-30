/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1650.Base
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part1

/-!
# The refutation of $1650_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1650

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o231000020310000330200001120, 0, 1, 3, 3, [], []⟩,
   ⟨4, 0o243000020430000440100003310, 0, 1, 3, 2, [], []⟩,
   ⟨4, 0o241000020230000420100001310, 0, 1, 3, 4, [0o00300004312], [0]⟩,
   ⟨4, 0o213000020310000130200003120, 0, 1, 3, 3, [], []⟩,
   ⟨4, 0o233000020330000330200003320, 0, 1, 1, 3, [], []⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 7)])
    (imports :=
      [(5, 0o311300030142000110420001440200032220)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1650
