/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1848.Base
public import Solution.Catalog.Atoms5.S4N0.RA1848.Part7
public import Solution.Catalog.Atoms5.S4N0.RA1848.Part9

/-!
# The refutation of $1848_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1848

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010210000120100001110, 0, 1, 4, 4, [0o00100032041, 0o10100002341, 0o20100032041,
    0o30200023410, 0o40200030421, 0o50100032140], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o121000010210000220100001110, 0, 1, 4, 4, [0o60100032041, 0o70100032041, 0o70100023041,
    0o100100031042], [0, 1, 2, 3]⟩,
   ⟨4, 0o211000020310000130100001110, 0, 1, 4, 4, [0o110100032041, 0o120100002143,
    0o130100002140], [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 2), (1, 4), (1, 1), (1, 3), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10),
       (0, 3)])
    (imports :=
      [(5, 0o112100010122000110410002240400012140), (5, 0o114100010122000110310004230400012140),
       (5, 0o114100010122000110410004240400012140), (5, 0o142100010211000420440002140100011410),
       (5, 0o131100010411000340440001140200011420), (5, 0o114100010241000120410004440400011140),
       (5, 0o112200010122000110410002240400022140), (5, 0o114200010122000110410004240400022140),
       (5, 0o214100020142000110410004440400012140), (5, 0o212100020133000110410002340400013140),
       (5, 0o114100010332000130410004340300012130), (4, 0o341000030410000440400001140)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1848
