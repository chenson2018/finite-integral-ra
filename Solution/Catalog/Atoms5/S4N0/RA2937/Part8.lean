/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2937.Base
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part7

/-!
# The refutation of $2937_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2937

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨3, 0o410000040100000110, 0, 1, 3, 4, [0o00100001230, 0o10100002130], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o441000040310000430300001130), (4, 0o441000040410000440300001130)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2937
