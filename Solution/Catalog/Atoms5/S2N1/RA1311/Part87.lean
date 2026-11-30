/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1311.Base
public import Solution.Catalog.Atoms5.S2N1.RA1311.Part76
public import Solution.Catalog.Atoms5.S2N1.RA1311.Part86

/-!
# The refutation of $1311_{1316}$, part 87
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1311

open Cslib.RelationAlgebra

/-- The lemmas of part 87. -/
def lemmas87 : List CycleCode.ChunkLemma :=
  [⟨4, 0o221000020410000230100001110, 0, 1, 2, 4, [0o00300034210, 0o10400042130, 0o20100021340,
    0o30100001342, 0o40400042130, 0o50100001342, 0o60100001342], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨4, 0o241000020310000340100001110, 0, 1, 2, 3, [0o71400043120, 0o100300034210, 0o110400042130,
    0o120100001243, 0o130300004132], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o241000020410000330100001110, 0, 1, 2, 4, [0o141100032140, 0o150100030142,
    0o150100020143], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 87 are well formed and occur in no representation. -/
theorem dead87 : ∀ p ∈ lemmas87.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas76.map (fun l => (l.n, l.code)),
       lemmas86.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 2), (1, 3), (1, 5), (1, 1), (1, 4), (1, 6), (0, 4), (1, 7), (1, 8), (1, 9),
       (1, 10), (0, 1), (1, 11)])
    (imports :=
      [(5, 0o122100010142000210410002330100012110), (5, 0o142200010421000330210002220100021110),
       (5, 0o421100030231000220310001440200011120), (5, 0o112100010233000120420002430100014210),
       (5, 0o241200020421000330210001220100021110), (5, 0o112100010233000120320002440200014220),
       (5, 0o112100010233000120420002430200014220), (5, 0o141200010321000340310001240100021110),
       (5, 0o224100020132000210310003440100012110), (5, 0o134200010321000440310003240100021110),
       (5, 0o112100010443000130220002320100014210), (5, 0o211100020342000140340001340200012320),
       (5, 0o231100020311000440410001130200011120), (5, 0o142200010121000310330002240100021410)])
    (CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead86 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1311
