/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1885.Base
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part9

/-!
# The refutation of $1885_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1885

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 1, 3, [0o00300003210, 0o10100002130], [0, 1]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o231000020210000320100001110), (4, 0o231000020310000330100001110)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1885
