/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part74

/-!
# The refutation of $2849_{3013}$, part 75
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 75. -/
def lemmas75 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 1, 4, [0o00200002310, 0o10200000321], [0, 1]⟩]

/-- The networks of the lemmas of part 75 are well formed and occur in no representation. -/
theorem dead75 : ∀ p ∈ lemmas75.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas74.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o121000010410000240100001110), (4, 0o111000010440000140200001420)])
    (CycleCode.dead_cons dead74 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
