/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part73

/-!
# The refutation of $758_{1316}$, part 74
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 74. -/
def lemmas74 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 2, 2, [0o00100002130, 0o10200001320, 0o11200001320], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 74 are well formed and occur in no representation. -/
theorem dead74 : ∀ p ∈ lemmas74.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas73.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o121000010210000220200001120), (4, 0o211000020420000130100001210)])
    (CycleCode.dead_cons dead73 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
