/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part92

/-!
# The refutation of $1160_{1316}$, part 93
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 93. -/
def lemmas93 : List CycleCode.ChunkLemma :=
  [⟨3, 0o410000030100000110, 0, 1, 2, 2, [0o00100002130, 0o10100002031], [0, 1]⟩]

/-- The networks of the lemmas of part 93 are well formed and occur in no representation. -/
theorem dead93 : ∀ p ∈ lemmas93.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas92.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o421000030210000220200001120), (4, 0o134000010210000420200003120)])
    (CycleCode.dead_cons dead92 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
