/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1873.Base
public import Solution.Catalog.Atoms5.S4N0.RA1873.Part3

/-!
# The refutation of $1873_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1873

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o321000030110000210200001120, 0, 1, 1, 4, [0o00200003412, 0o10300014320, 0o20400043210],
    [0, 1, 2]⟩,
   ⟨4, 0o221000020430000240100001310, 0, 1, 2, 4, [0o30400040321, 0o40100021340, 0o50300014023,
    0o60100023041], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 6), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o112100010223000120420002240100013210), (5, 0o421200040231000220310001330100021110),
       (5, 0o434100040321000330110004210200011120), (5, 0o212400020131000110220002320400041240),
       (5, 0o422300040241000220410002440200031120), (5, 0o414200040231000120310004330200021120),
       (5, 0o233400020122000310210003220400042140)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1873
