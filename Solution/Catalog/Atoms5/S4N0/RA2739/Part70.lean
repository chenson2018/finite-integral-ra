/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2739.Base
public import Solution.Catalog.Atoms5.S4N0.RA2739.Part69

/-!
# The refutation of $2739_{3013}$, part 70
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2739

open Cslib.RelationAlgebra

/-- The lemmas of part 70. -/
def lemmas70 : List CycleCode.ChunkLemma :=
  [⟨4, 0o311000030110000110100001110, 0, 1, 2, 3, [0o00100003241, 0o10200032410, 0o00100002341,
    0o20200032410, 0o10200023410, 0o30200032410], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o131000010310000330100001110, 0, 1, 3, 3, [0o40100013240, 0o50300034120, 0o60100031240,
    0o70100031240, 0o50300024130, 0o70100021340, 0o100100031240], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨4, 0o141000010310000430100001110, 0, 1, 3, 3, [0o110300014032, 0o120300034120,
    0o130100031240, 0o140100031240, 0o150200021403, 0o160100031240, 0o170100031240], [0, 1, 2, 3,
    4, 5, 6]⟩]

/-- The networks of the lemmas of part 70 are well formed and occur in no representation. -/
theorem dead70 : ∀ p ∈ lemmas70.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas69.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 11),
       (0, 12), (0, 13), (0, 10), (0, 14), (0, 15)])
    (imports :=
      [(5, 0o112100010331000130210002320300011130), (5, 0o341100030211000420320001130100011210),
       (5, 0o331100030311000330320001130100011210), (5, 0o341100030411000440320001130100011210),
       (5, 0o333100030111000310110003110300011130), (5, 0o331100030313000330310001130100013110),
       (5, 0o312100030331000130210002320300011130), (5, 0o313100030331000130210003320300011130),
       (5, 0o313100030331000130310003330300011130), (5, 0o314300030311000130110004110100031110),
       (5, 0o441100040313000430310001130100013110), (5, 0o412100040331000130210002320300011130),
       (5, 0o414100040331000130210004320300011130), (5, 0o331100030314000330310001130100014110),
       (5, 0o412100040331000130310002330300011130), (5, 0o414100040331000130310004330300011130)])
    (CycleCode.dead_cons dead69 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2739
