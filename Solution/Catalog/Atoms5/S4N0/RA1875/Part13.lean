/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1875.Base
public import Solution.Catalog.Atoms5.S4N0.RA1875.Part12

/-!
# The refutation of $1875_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1875

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 1, 3, [0o00300003120, 0o10100002130], [0, 1]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o321000030210000220100001110), (4, 0o231000020310000330100001110)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1875
