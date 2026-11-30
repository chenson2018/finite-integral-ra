/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0358.Base
public import Solution.Catalog.Atoms5.S2N1.RA0358.Part7

/-!
# The refutation of $358_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA358

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 2, [0o00200002310, 0o10200002310, 0o20100002130], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o111000010210000120100001110), (4, 0o211000020210000120100001110),
       (4, 0o131000010210000420100001110)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA358
