/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part22

/-!
# The refutation of $2949_{3013}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 1, 4, [0o00300003210, 0o10100001230], [0, 1]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o241000020210000420100001110), (4, 0o241000020310000430100001110)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
