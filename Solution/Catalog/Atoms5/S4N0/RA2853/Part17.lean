/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2853.Base
public import Solution.Catalog.Atoms5.S4N0.RA2853.Part16

/-!
# The refutation of $2853_{3013}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2853

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010410000140100001110, 0, 1, 3, 2, [0o00100012043, 0o10200021430, 0o20100001342,
    0o30100012043, 0o40100023041, 0o50100023041], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o411000040210000120100001110, 0, 1, 3, 2, [0o60100023041, 0o70100023041, 0o100400040231,
    0o110100023041], [0, 1, 2, 3]⟩,
   ⟨4, 0o141000010410000440100001110, 0, 1, 3, 2, [0o120100032140, 0o130100032041,
    0o130100023041, 0o140300034120], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 4), (0, 1), (0, 3), (0, 5), (0, 7), (0, 8), (0, 6), (0, 9), (0, 10),
       (0, 11), (0, 12)])
    (imports :=
      [(5, 0o412100040131000110310002330200011120), (5, 0o431100040211000320330001130100011310),
       (5, 0o113100010124000110410003240300014130), (5, 0o412100040141000110310002430200011120),
       (5, 0o114400010131000110310004330200041120), (5, 0o114400010141000110310004430200041120),
       (5, 0o412200040131000110310002330200021120), (5, 0o412200040141000110310002430200021120),
       (5, 0o332200030111000310420002140100021210), (5, 0o413200040141000110310003430200021120),
       (5, 0o143100010431000440210003320300011130), (5, 0o114400010134000110310004330200044120),
       (5, 0o441100040243000420410001440100013110)])
    (CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2853
