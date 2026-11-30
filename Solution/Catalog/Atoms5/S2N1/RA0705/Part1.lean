/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0705.Base
public import Solution.Catalog.Atoms5.S2N1.RA0705.Part0

/-!
# The refutation of $705_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA705

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o323100040432000230310004440100012110, 0, 1, 3, 3, [0o00300045231], [0]⟩,
   ⟨5, 0o423100030341000240310004340200011120, 0, 1, 1, 2, [0o10100143250], [0]⟩,
   ⟨5, 0o212400020132000110110002410400032130, 0, 1, 4, 4, [0o20100431052, 0o30100314052,
    0o31100403152], [0, 1, 2]⟩,
   ⟨5, 0o123200010142000210210004320200022120, 0, 1, 4, 3, [0o40400451302, 0o50400154203], [0,
    1]⟩,
   ⟨5, 0o224100020122000210220003220400012230, 0, 1, 4, 4, [0o60200421503, 0o60200431502,
    0o70500514032], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 5), (0, 4), (0, 6), (0, 7)])
    (imports :=
      [(6, 0o131210010423300430343001240330024340300144440),
       (6, 0o434220030423100430341003240310024340100211110),
       (6, 0o224110020321100240431003230410011430200111120),
       (6, 0o322110040243100220431002330410014430200111120),
       (6, 0o231220020333100440322001440210024220100212110),
       (6, 0o442230030323100340221002220110024210200411120),
       (6, 0o243120020212100320342004140320012340200212220),
       (6, 0o443220030342200340122004310220022220100222210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA705
