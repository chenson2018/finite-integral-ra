/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1650.Base
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part12

/-!
# The refutation of $1650_{3013}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1650

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨4, 0o214000020210000120100004110, 0, 1, 3, 2, [0o00000030124, 0o10400041032, 0o20400040213,
    0o30200023410], [0, 1, 2, 3]⟩,
   ⟨4, 0o141000010320000430200001220, 0, 1, 4, 4, [0o40100003142, 0o50300004132, 0o60100003142,
    0o70000032014, 0o100000020314, 0o110200001423], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o244000020210000420100004110, 0, 1, 3, 2, [0o120400040213, 0o130200031420,
    0o140100031042, 0o150400041032], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 2), (0, 1), (0, 3), (0, 4), (0, 6), (0, 8), (0, 5), (0, 7), (0, 9), (0, 10),
       (0, 11), (0, 12), (0, 13)])
    (imports :=
      [(5, 0o412100040113000110220002120100013210), (5, 0o234100020112000310410004140200012120),
       (5, 0o342100030114000410220002120100014210), (5, 0o242100020414000440230002120100014310),
       (5, 0o124200010411000240430004140100021310), (5, 0o421200040421000240430001240100021310),
       (5, 0o124200010431000240430004340100021310), (5, 0o114100010234000120240004320400014440),
       (5, 0o213400020124000110420003240400044240), (5, 0o242100020434000440430002340100014310),
       (5, 0o312100030114000110220002120400014240), (5, 0o442400040221000420130002210100041310),
       (5, 0o441200040122000410310001230400022140), (5, 0o234400020142000310410004440200042120)])
    (CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1650
