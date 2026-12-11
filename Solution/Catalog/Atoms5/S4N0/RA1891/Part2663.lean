/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2662

/-!
# The refutation of $1891_{3013}$, part 2663
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2663. -/
def lemmas2663 : List CycleCode.ChunkLemma :=
  [⟨6, 0o134340010433400340143004310430033440300443330, 0, 1, 4, 4, [0o00201524603,
    0o00201435602], [0, 1]⟩]

/-- The networks of the lemmas of part 2663 are well formed and occur in no representation. -/
theorem dead2663 : ∀ p ∈ lemmas2663.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2662.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(7, 0o343434030411430440313103130344041130430343440304314330)])
    (CycleCode.dead_cons dead2662 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
