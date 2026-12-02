/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part72

/-!
# The refutation of $758_{1316}$, part 73
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 73. -/
def lemmas73 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 2, 3, [0o00200031420, 0o11100032041, 0o11100023041,
    0o21100032041], [0, 1, 2, 3]⟩,
   ⟨4, 0o211000020420000130100001210, 0, 1, 1, 3, [0o30000031024, 0o40100012043, 0o50000013024,
    0o61100012043], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 73 are well formed and occur in no representation. -/
theorem dead73 : ∀ p ∈ lemmas73.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas72.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 4), (0, 6), (0, 3), (0, 5)])
    (imports :=
      [(5, 0o221100020422000230220001220100012210), (5, 0o113200010122000110220004220400022230),
       (5, 0o113200010132000110220004420400022230), (5, 0o112100010134000110210002420300013140),
       (5, 0o314100040232000120110003410400012130), (5, 0o113400010121000110210004220400031130),
       (5, 0o413100030232000120110004410400012130)])
    (CycleCode.dead_cons dead72 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
