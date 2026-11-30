/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part25
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part34
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part36

/-!
# The refutation of $1854_{3013}$, part 37
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 37. -/
def lemmas37 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110300001130, 0, 1, 4, 4, [0o00200010432, 0o10100031042, 0o20100021043,
    0o10100021043, 0o30300014032, 0o40100021043, 0o20100031042, 0o40100031042, 0o50100031240], [0,
    1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨4, 0o111000010310000130200001120, 0, 1, 2, 3, [0o60300004103, 0o70000000214, 0o100100021043,
    0o70100000341, 0o110100021043, 0o120300034120, 0o130100021043], [0, 1, 1, 0, 2, 3, 4, 5, 3,
    6]⟩,
   ⟨4, 0o131000010310000330100001110, 0, 1, 4, 4, [0o140300004132, 0o150100021340,
    0o150100031240, 0o160100003241], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 37 are well formed and occur in no representation. -/
theorem dead37 : ∀ p ∈ lemmas37.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas25.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (0, 0), (1, 3), (2, 6), (2, 8), (2, 7),
       (2, 9), (2, 10), (2, 11), (2, 12)])
    (imports :=
      [(5, 0o341100030411000440220001120100011210), (5, 0o113100010341000130410003440200011120),
       (5, 0o112100010341000130410002440400011140), (5, 0o431100040433000340110001310100013110),
       (5, 0o113100010341000130410003440400011140), (5, 0o114100010143000110410004440400013140),
       (4, 0o321000030210000220100001110), (4, 0o122000010310000230300002130),
       (5, 0o312100030231000120210002320200011120), (5, 0o312100030231000120210002320400011140),
       (5, 0o211100020342000130320001430100012210), (5, 0o314100030231000120210004320400011140),
       (5, 0o411100040433000140330001330100013310), (5, 0o313100030341000130410003440400011140),
       (5, 0o114100010143000110430004440400013340)])
    (CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
