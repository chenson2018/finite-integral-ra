/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28

/-!
# The refutation of $2820_{3013}$, part 29
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 29. -/
def lemmas29 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324200030342000230420004440400022240, 0, 1, 4, 4, [0o00400051342, 0o10400051032], [0,
    1]⟩]

/-- The networks of the lemmas of part 29 are well formed and occur in no representation. -/
theorem dead29 : ∀ p ∈ lemmas29.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 0)])
    (imports :=
      [(6, 0o442220040433300440444002340330023430200234320),
       (5, 0o444400040444000440220004420300044230)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
