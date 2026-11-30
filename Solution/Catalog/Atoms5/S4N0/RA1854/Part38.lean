/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part37

/-!
# The refutation of $1854_{3013}$, part 38
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 38. -/
def lemmas38 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 3, [0o00100002031, 0o10100000132, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 38 are well formed and occur in no representation. -/
theorem dead38 : ∀ p ∈ lemmas38.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas37.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o111000010110000110300001130), (4, 0o111000010310000130200001120),
       (4, 0o131000010310000330100001110)])
    (CycleCode.dead_cons dead37 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
