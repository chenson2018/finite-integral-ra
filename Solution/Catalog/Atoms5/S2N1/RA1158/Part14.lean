/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1158.Base
public import Solution.Catalog.Atoms5.S2N1.RA1158.Part13

/-!
# The refutation of $1158_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1158

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨5, 0o223400020222000220220004220200032220, 0, 1, 4, 4, [0o00300135402, 0o00300125403,
    0o10500501432, 0o20500541032], [0, 1, 2, 3]⟩,
   ⟨5, 0o222200020222000220220002220400022230, 0, 1, 1, 4, [0o30100432150, 0o40200432510,
    0o40200342510, 0o40200243510], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 8), (0, 9), (0, 10), (0, 56), (0, 57)])
    (imports :=
      [(6, 0o234220020222200420231003220420022430200221220),
       (6, 0o341220040232200320422001430220022220200222220),
       (6, 0o243220020342200340222004320220022220200222220),
       (6, 0o222220020222200220222002220340022240100222310),
       (6, 0o224220020222200220222003220410022230400222130)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1158
