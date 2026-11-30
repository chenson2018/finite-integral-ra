/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2853.Base
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part17

/-!
# The refutation of $2853_{3013}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2853

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 4, [0o00200002310, 0o10200001320, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o111000010410000140100001110), (4, 0o411000040210000120100001110),
       (4, 0o141000010410000440100001110)])
    (CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2853
