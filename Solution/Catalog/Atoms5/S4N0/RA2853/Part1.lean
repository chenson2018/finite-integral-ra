/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2853.Base
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part0

/-!
# The refutation of $2853_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2853

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o431300040241000320310001430200031120, 0, 1, 3, 3, [], []⟩,
   ⟨5, 0o231300020441000340310001430200031120, 0, 1, 3, 3, [], []⟩,
   ⟨5, 0o421400040131000210310001330200041120, 0, 1, 3, 3, [], []⟩,
   ⟨5, 0o413300040211000120330003130200031320, 0, 1, 1, 3, [], []⟩,
   ⟨5, 0o424100040131000210310004330200011120, 0, 1, 3, 3, [], []⟩,
   ⟨5, 0o324400030244000220330004430100044310, 0, 1, 2, 3, [0o00000413205, 0o00000314205,
    0o10000431205], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 24), (0, 25)])
    (imports :=
      [(6, 0o432440040431300340241002320310041430200431120),
       (6, 0o342440030424400440313002230310044130200443120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2853
