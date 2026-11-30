/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1852.Base
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part7
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part10

/-!
# The refutation of $1852_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1852

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨4, 0o321000030210000220100001110, 0, 1, 2, 3, [0o00400043210, 0o10300034120, 0o20400043210,
    0o10300024130, 0o30300004321, 0o40400043210, 0o20400042310, 0o40400042310], [0, 1, 2, 3, 4, 5,
    6, 7]⟩,
   ⟨4, 0o442000040420000440400002240, 0, 1, 4, 4, [0o50200021430, 0o61100003041, 0o50200031420,
    0o70100013240, 0o61100002041], [0, 1, 2, 3, 1, 4, 4, 1]⟩,
   ⟨4, 0o211000020110000110200001120, 0, 1, 1, 4, [0o100000003214, 0o100000002314,
    0o110000032014], [0, 1, 2]⟩,
   ⟨4, 0o323000030320000230300003230, 0, 1, 2, 2, [0o121400042310, 0o130200031402,
    0o130200020413], [0, 1, 2]⟩,
   ⟨4, 0o344000030440000440300004430, 0, 1, 1, 2, [0o140000032104, 0o150000013204], [0, 1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (3, 1), (3, 2), (0, 0), (3, 3), (3, 5), (1, 0), (2, 11), (3, 6), (3, 7), (0, 5),
       (3, 10), (3, 12), (3, 13)])
    (imports :=
      [(5, 0o113200010321000130210003220100021110), (5, 0o223100020312000230210003120100012110),
       (5, 0o313200030321000130210003220100021110), (5, 0o211100020223000120320001230200013220),
       (5, 0o323200030321000230210003220100021110), (5, 0o414200040444000140240004420200024420),
       (4, 0o344000030440000440400004440), (5, 0o444400040422000440220004220400042240),
       (5, 0o112100010213000120120002110400013240), (5, 0o211300020113000110210001120400033140),
       (5, 0o113300010223000120320003230200033220), (5, 0o233300020233000320210003320200033120),
       (5, 0o344200030442000440320004430100022210), (5, 0o443200040344000430440003440100024410)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1852
