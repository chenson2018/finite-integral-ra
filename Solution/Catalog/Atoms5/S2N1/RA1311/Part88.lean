/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1311.Base
public import Solution.Catalog.Atoms5.S2N1.RA1311.Part87

/-!
# The refutation of $1311_{1316}$, part 88
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1311

open Cslib.RelationAlgebra

/-- The lemmas of part 88. -/
def lemmas88 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 1, 3, [0o00100002130, 0o10100001230, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 88 are well formed and occur in no representation. -/
theorem dead88 : ∀ p ∈ lemmas88.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas87.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o221000020410000230100001110), (4, 0o241000020310000340100001110),
       (4, 0o241000020410000330100001110)])
    (CycleCode.dead_cons dead87 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1311
