/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part127

/-!
# The refutation of $1162_{1316}$, part 128
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 128. -/
def lemmas128 : List CycleCode.ChunkLemma :=
  [⟨3, 0o410000030100000110, 0, 1, 2, 2, [0o00100002130, 0o10100001230], [0, 1]⟩]

/-- The networks of the lemmas of part 128 are well formed and occur in no representation. -/
theorem dead128 : ∀ p ∈ lemmas128.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas127.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o421000030210000220200001120), (4, 0o321000040310000240200001120)])
    (CycleCode.dead_cons dead127 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
