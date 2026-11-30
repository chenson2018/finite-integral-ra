/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part8

/-!
# The refutation of $1017_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o334200040224000420210003220100023110, 0, 1, 4, 2, [0o00400354210, 0o10400354120,
    0o20400253410], [0, 1, 2]⟩,
   ⟨5, 0o441200030224000320210001220100023110, 0, 1, 4, 2, [0o30400253410, 0o40400354210,
    0o50400354120], [0, 1, 2]⟩,
   ⟨5, 0o132100010242000420120002310100012210, 0, 1, 2, 3, [0o60200321504, 0o31300235401,
    0o70400354021], [0, 1, 2]⟩,
   ⟨5, 0o342400040242000320420002330100032210, 0, 1, 2, 1, [0o100200234501, 0o110200324501,
    0o120400254031], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (0, 9)])
    (imports :=
      [(6, 0o242240020122300310342002240210022320100342110),
       (6, 0o242240020422300330432002230210022420100342110),
       (6, 0o224210020232300220424003430420022230100143210),
       (6, 0o223210020212300220324004140120022210100143210),
       (6, 0o232240020422300430412002230210022120100342110),
       (6, 0o232240020322300440142002210210022320100342110),
       (6, 0o242210020122400310412002230210022120100132110),
       (6, 0o212240020322300140132002210210022420100342110),
       (6, 0o232240020422400430142002210210022320100332110),
       (6, 0o242240020322400340342002240210022320100332110),
       (6, 0o232240020322100440432002230210022420400312130)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1017
