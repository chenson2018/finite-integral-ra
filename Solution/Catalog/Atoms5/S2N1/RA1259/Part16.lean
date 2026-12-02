/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1259.Base
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part15

/-!
# The refutation of $1259_{1316}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1259

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 2, 3, [0o00100000021], [0]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o210000020300000140)])
    (CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1259
