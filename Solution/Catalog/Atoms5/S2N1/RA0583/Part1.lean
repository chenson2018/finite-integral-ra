/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0583.Base
public import Solution.Catalog.Atoms5.S2N1.RA0583.Part0

/-!
# The refutation of $583_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA583

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o243400020434000330440004430100033310, 0, 1, 4, 2, [0o00200243501, 0o10000042135,
    0o10000032145, 0o20200243501], [0, 1, 2, 3]⟩,
   ⟨5, 0o442400030133000310320002440400034230, 0, 1, 4, 4, [0o30100341052, 0o40100310254,
    0o50100341052, 0o60100310254, 0o70100341052], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o243400020434000330420004430100033210, 0, 1, 2, 2, [], []⟩,
   ⟨5, 0o343200040434000330320004440100023210, 0, 1, 4, 2, [0o100000421305], [0]⟩,
   ⟨5, 0o434300030343000440320003340100044210, 0, 1, 2, 2, [0o110000431205], [0]⟩,
   ⟨5, 0o324400040443000230440003330300034340, 0, 1, 2, 1, [0o50000142035], [0]⟩,
   ⟨5, 0o443200030343000340320004340400024230, 0, 1, 2, 2, [0o120500541023], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 19)])
    (imports :=
      [(6, 0o331440040234300420343001440320033340100344210),
       (6, 0o331340040432300430434001430420042430100343210),
       (6, 0o334440040234300420343003440320033340100344210),
       (6, 0o333110040243400420434004330420014430100133210),
       (6, 0o331330040443200430243001320430044330100424410),
       (6, 0o333310040243400420434004330420044430300133240),
       (6, 0o331430040443200430243001320430034330100424410),
       (6, 0o333410040243400420434004330420034430300133240),
       (6, 0o433220030332200440412004430410022130400222130),
       (6, 0o443320030433200330412004430210044120200222120),
       (6, 0o422410030324400240443002230240033320400134330)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA583
