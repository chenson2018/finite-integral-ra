/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2739.Base
public import Solution.Catalog.Atoms5.S4N0.RA2739.Part70

/-!
# The refutation of $2739_{3013}$, part 71
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2739

open Cslib.RelationAlgebra

/-- The lemmas of part 71. -/
def lemmas71 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 3, [0o00300003120, 0o10100002130, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 71 are well formed and occur in no representation. -/
theorem dead71 : ∀ p ∈ lemmas71.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas70.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o311000030110000110100001110), (4, 0o131000010310000330100001110),
       (4, 0o141000010310000430100001110)])
    (CycleCode.dead_cons dead70 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2739
