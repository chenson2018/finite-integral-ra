/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1226.Base
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part15

/-!
# The refutation of $1226_{1316}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 4, [0o00300003120, 0o10300003210], [0, 1]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o411000030110000110100001110), (4, 0o341000040110000310100001110)])
    (CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
