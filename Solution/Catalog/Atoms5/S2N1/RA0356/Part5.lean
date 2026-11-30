/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0356.Base
public import Solution.Catalog.Atoms5.S2N1.RA0356.Part4

/-!
# The refutation of $356_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA356

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110200001120, 0, 1, 2, 3, [0o00300034012, 0o10300024013, 0o10300034012,
    0o20300034012], [0, 1, 2, 3]⟩,
   ⟨4, 0o211000020210000120100001110, 0, 1, 2, 4, [0o30300034120, 0o40100032140, 0o50100032140,
    0o60100032140], [0, 1, 2, 3]⟩,
   ⟨4, 0o311000040210000120100001110, 0, 1, 2, 1, [0o70400040231, 0o100200012430, 0o110100032041,
    0o30100002341], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 5), (0, 4), (0, 6), (0, 7), (0, 9), (0, 8)])
    (imports :=
      [(5, 0o111100010231000120210001420100011110), (5, 0o111100010234000120210001420100013110),
       (5, 0o311100040234000120210001420100013110), (5, 0o112100010422000130210002220100012110),
       (5, 0o213100020221000120310004240200011120), (5, 0o212100020231000120310002440200011120),
       (5, 0o213100020231000120310004440200011120), (5, 0o211100020111000110420001130100011210),
       (5, 0o211100020141000110420001330100011210), (5, 0o311100040122000110210001220100012110)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA356
