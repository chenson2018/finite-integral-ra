/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1298.Base
public import Solution.Catalog.Atoms5.S2N1.RA1298.Part2

/-!
# The refutation of $1298_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1298

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨3, 0o410000030400000130, 0, 1, 4, 4, [0o00000001203, 0o10100001230], [0, 1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o343000040110000310400004130), (4, 0o334000040210000420300003140)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1298
