/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part75

/-!
# The refutation of $758_{1316}$, part 76
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 76. -/
def lemmas76 : List CycleCode.ChunkLemma :=
  [⟨1, 0o0, 0, 0, 1, 1, [0o00100000010], [0]⟩]

/-- The networks of the lemmas of part 76 are well formed and occur in no representation. -/
theorem dead76 : ∀ p ∈ lemmas76.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas75.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(2, 0o100000010)])
    (CycleCode.dead_cons dead75 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
