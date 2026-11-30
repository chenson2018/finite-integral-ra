/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2845.Base
public import Solution.Catalog.Atoms5.S4N0.RA2845.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2845.Part9

/-!
# The refutation of $2845_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2845

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110200001120, 0, 1, 1, 3, [0o00200032410, 0o10100003142, 0o10100002143,
    0o20200032410], [0, 1, 2, 3]⟩,
   ⟨4, 0o121000010210000220100001110, 0, 1, 1, 4, [0o30400043210, 0o40100021340, 0o40100031240,
    0o50100031240], [0, 1, 2, 3]⟩,
   ⟨4, 0o411000040210000120100001110, 0, 1, 3, 2, [0o60100023041, 0o70200032410, 0o100200032410,
    0o110300004231], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7), (1, 8), (1, 6), (0, 10)])
    (imports :=
      [(5, 0o121100010211000220310001130200011120), (5, 0o121100010141000210310001430200011120),
       (5, 0o141100010411000440310001130200011120), (5, 0o114100010121000110210004220100011110),
       (5, 0o211100020241000120410001440100011110), (5, 0o214100020241000120410004440100011110),
       (5, 0o412200040131000110310002330200021120), (5, 0o441100040221000420230001220100011310),
       (5, 0o421100040321000230230001220100011310), (4, 0o342000030420000440100002210)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2845
