/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1883.Base
public import Solution.Catalog.Atoms5.S4N0.RA1883.Part0

/-!
# The refutation of $1883_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1883

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o212300020443000140210002420300033130, 0, 1, 4, 4, [0o00500503412, 0o10500540231], [0,
    1]⟩,
   ⟨5, 0o324400030244000220440004440400044440, 0, 1, 3, 4, [0o20100431250], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o441420040333100430244001320210043420200214120),
       (6, 0o442440040312200430133002110420042340400423240),
       (6, 0o342440030424400440444002240440044440300444430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1883
