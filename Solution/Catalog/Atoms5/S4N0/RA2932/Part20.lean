/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2932.Base
public import Solution.Catalog.Atoms5.S4N0.RA2932.Part19

/-!
# The refutation of $2932_{3013}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2932

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨4, 0o211000020110000110100001110, 0, 1, 1, 4, [0o00100003241, 0o10100001243, 0o20100001342,
    0o10100001342, 0o30400040231, 0o20100001243, 0o30400040321], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨4, 0o211000020210000120100001110, 0, 1, 1, 4, [0o10300004312, 0o40300034210, 0o50400043120,
    0o60300034120, 0o70100023041], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o141000010210000420100001110, 0, 1, 3, 4, [0o100200012430, 0o110100023041,
    0o120100031240, 0o130100001243], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (0, 4), (0, 7), (0, 8), (0, 9), (0, 10),
       (0, 11)])
    (imports :=
      [(5, 0o111100010211000120110001110400011140), (5, 0o111100010141000110120001410200011220),
       (5, 0o111100010141000110420001440100011210), (5, 0o124400010111000210210004120100041110),
       (5, 0o221100020141000210210001420100011110), (5, 0o441100040121000410210001220100011110),
       (5, 0o112100010421000140210002220100011110), (5, 0o212200020141000110110002410400021140),
       (5, 0o244100020211000420330004130100011310), (5, 0o112200010144000110310002430400024140),
       (5, 0o413100040241000120310003430300011130), (5, 0o113100010244000120310003430400014140)])
    (CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2932
