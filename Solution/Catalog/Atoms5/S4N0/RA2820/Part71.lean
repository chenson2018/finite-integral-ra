/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part70

/-!
# The refutation of $2820_{3013}$, part 71
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 71. -/
def lemmas71 : List CycleCode.ChunkLemma :=
  [⟨3, 0o410000040100000110, 0, 1, 2, 4, [0o01100000132, 0o11100001032, 0o21100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 71 are well formed and occur in no representation. -/
theorem dead71 : ∀ p ∈ lemmas71.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas70.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 2)])
    (imports :=
      [(4, 0o131000010440000340300001430), (4, 0o144000010310000430200004120),
       (4, 0o441000040410000440300001130)])
    (CycleCode.dead_cons dead70 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
