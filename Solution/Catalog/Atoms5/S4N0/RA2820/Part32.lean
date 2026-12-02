/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31

/-!
# The refutation of $2820_{3013}$, part 32
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 32. -/
def lemmas32 : List CycleCode.ChunkLemma :=
  [⟨5, 0o433300040444000340330003430200034320, 0, 1, 3, 4, [0o00000431205, 0o11300045230], [0,
    1]⟩]

/-- The networks of the lemmas of part 32 are well formed and occur in no representation. -/
theorem dead32 : ∀ p ∈ lemmas32.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas29.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 0)])
    (imports :=
      [(6, 0o433310040444200340324003430310034230300124130),
       (5, 0o324200030342000230420004440400022240)])
    (CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
