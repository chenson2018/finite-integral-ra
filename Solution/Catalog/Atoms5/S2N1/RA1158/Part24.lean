/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1158.Base
public import Solution.Catalog.Atoms5.S2N1.RA1158.Part23

/-!
# The refutation of $1158_{1316}$, part 24
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1158

open Cslib.RelationAlgebra

/-- The lemmas of part 24. -/
def lemmas24 : List CycleCode.ChunkLemma :=
  [⟨3, 0o410000030100000110, 0, 1, 1, 3, [0o00200002310, 0o10200002310], [0, 1]⟩]

/-- The networks of the lemmas of part 24 are well formed and occur in no representation. -/
theorem dead24 : ∀ p ∈ lemmas24.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas23.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o141000010310000340100001110), (4, 0o441000030310000340100001110)])
    (CycleCode.dead_cons dead23 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1158
