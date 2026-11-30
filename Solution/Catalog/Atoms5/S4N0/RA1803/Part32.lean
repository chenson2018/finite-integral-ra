/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part31

/-!
# The refutation of $1803_{3013}$, part 32
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 32. -/
def lemmas32 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 2, 2, [0o00100002130, 0o10100002130, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 32 are well formed and occur in no representation. -/
theorem dead32 : ∀ p ∈ lemmas32.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas31.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o121000010210000220200001120), (4, 0o131000010210000320200001120),
       (4, 0o141000010210000420200001120)])
    (CycleCode.dead_cons dead31 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
