/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0358.Base
public import Solution.Catalog.Atoms5.S2N1.RA0358.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0358.Part6

/-!
# The refutation of $358_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA358

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010210000120100001110, 0, 1, 4, 3, [0o00100030142, 0o10300004213, 0o20100031240,
    0o30200000412, 0o40100001243], [0, 1, 2, 3, 4, 3]⟩,
   ⟨4, 0o211000020210000120100001110, 0, 1, 4, 4, [0o50100031042, 0o30200000432, 0o30200000421],
    [0, 1, 2, 2]⟩,
   ⟨4, 0o131000010210000420100001110, 0, 1, 4, 4, [0o60300024130, 0o70100031042, 0o30200000421],
    [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 1), (0, 0), (1, 3), (1, 4), (1, 5)])
    (imports :=
      [(5, 0o111100010141000110420001330100011210), (5, 0o411100030134000110210001420100013110),
       (5, 0o114100010241000120110003310300011140), (4, 0o411000030340000140200001320),
       (4, 0o241000020310000340400001130), (5, 0o113200010132000110410004430400022130),
       (5, 0o321100040413000230410001130100014110), (5, 0o313100040132000110410004430400012130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA358
