/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part10

/-!
# The refutation of $2955_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨3, 0o210000020100000110, 0, 1, 1, 4, [0o00300003120, 0o10300003120], [0, 1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o421000040210000220100001110), (4, 0o431000040210000320100001110)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
