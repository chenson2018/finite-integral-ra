/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2988.Base
public import Solution.Catalog.Atoms5.S4N0.RA2988.Part394

/-!
# The refutation of $2988_{3013}$, part 395
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2988

open Cslib.RelationAlgebra

/-- The lemmas of part 395. -/
def lemmas395 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 4, [0o00100002031, 0o10100000231, 0o20100000231], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 395 are well formed and occur in no representation. -/
theorem dead395 : ∀ p ∈ lemmas395.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas394.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o111000010110000110400001140), (4, 0o111000010310000130400001140),
       (4, 0o111000010410000140400001140)])
    (CycleCode.dead_cons dead394 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2988
