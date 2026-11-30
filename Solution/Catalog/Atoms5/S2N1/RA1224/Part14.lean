/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part13

/-!
# The refutation of $1224_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 4, [0o00300003120, 0o10100002031], [0, 1]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(4, 0o411000030110000110100001110), (4, 0o141000010110000310400001130)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
