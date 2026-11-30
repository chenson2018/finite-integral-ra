/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part6

/-!
# The refutation of $2650_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o431200040221000320210001220100021110, 0, 1, 3, 2, [0o00400254310, 0o10400354120,
    0o20400354210], [0, 1, 2]⟩,
   ⟨5, 0o332100030242000320120002410100012210, 0, 1, 2, 3, [0o30300235140, 0o40400354021,
    0o50400352410], [0, 1, 2]⟩,
   ⟨5, 0o433200040224000320240003220100024410, 0, 1, 3, 2, [0o60200320514, 0o11200130524,
    0o70400354120], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)])
    (imports :=
      [(6, 0o232210020122300310412002240210022120100132110),
       (6, 0o242210020322300430132002210210022320100132110),
       (6, 0o242210020422300440312002230210022120100132110),
       (6, 0o221320020243200220312001430210033120100222110),
       (6, 0o232240020322300330132002210210022320100432110),
       (6, 0o223420020243200220312003430210043120100222110),
       (6, 0o242240020422300440312002230210022120300432130),
       (6, 0o242240020422300440332002230210022320400432140)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
