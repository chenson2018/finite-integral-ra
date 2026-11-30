/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1650.Base
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part13

/-!
# The refutation of $1650_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1650

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 4, 2, [0o00300003120, 0o10100000231, 0o20300003120], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o214000020210000120100004110), (4, 0o141000010320000430200001220),
       (4, 0o244000020210000420100004110)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1650
