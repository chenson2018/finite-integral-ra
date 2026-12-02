/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2988.Base
public import Solution.Catalog.Atoms5.S4N0.RA2988.Part395

/-!
# The refutation of $2988_{3013}$, part 396
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2988

open Cslib.RelationAlgebra

/-- The lemmas of part 396. -/
def lemmas396 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 1, 1, [0o00200000210], [0]⟩]

/-- The networks of the lemmas of part 396 are well formed and occur in no representation. -/
theorem dead396 : ∀ p ∈ lemmas396.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas395.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o110000010100000110)])
    (CycleCode.dead_cons dead395 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2988
