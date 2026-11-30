/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1156.Base
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part11

/-!
# The refutation of $1156_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1156

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110400001130, 0, 1, 1, 2, [0o00300034102, 0o10300034102, 0o10300024103,
    0o20100031240], [0, 1, 2, 3]⟩,
   ⟨4, 0o411000030410000130100001110, 0, 1, 2, 2, [0o30300034021, 0o40100031042, 0o50300034021,
    0o60100032041], [0, 1, 2, 3]⟩,
   ⟨4, 0o411000030310000140100001110, 0, 1, 2, 2, [0o71200002431, 0o101100032140, 0o110100032140,
    0o120100032140], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (1, 0), (0, 0), (2, 7), (2, 8)])
    (imports :=
      [(5, 0o311100040214000120410001130100013110), (5, 0o411100030214000120410001130100013110),
       (5, 0o114100010124000110410003230100013110), (5, 0o214100020222000120110003210400012130),
       (5, 0o113400010123000110210004220200034120), (5, 0o314100040242000120110003310400012130),
       (5, 0o414100030134000110210003420200013120), (4, 0o244000020220000320100003210),
       (5, 0o314100040421000130210003220200011120), (5, 0o412100030341000140210002320200011120),
       (5, 0o414100030341000140210003320200011120)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1156
