/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1259.Base
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part14

/-!
# The refutation of $1259_{1316}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1259

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020300000140, 0, 1, 4, 2, [0o00300003102, 0o10100001230, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o232000020320000440100002210), (4, 0o223000020310000240300004140),
       (4, 0o241000020230000320300001440)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1259
