/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2932.Base
public import Solution.Catalog.Atoms5.S4N0.RA2932.Part20

/-!
# The refutation of $2932_{3013}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2932

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 2, [0o00300003120, 0o10200002310, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o211000020110000110100001110), (4, 0o211000020210000120100001110),
       (4, 0o141000010210000420100001110)])
    (CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2932
