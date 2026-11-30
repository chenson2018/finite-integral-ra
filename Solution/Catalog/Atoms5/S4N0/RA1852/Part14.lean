/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1852.Base
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part13

/-!
# The refutation of $1852_{3013}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1852

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨4, 0o211000020110000110100001110, 0, 1, 2, 4, [0o00100013042, 0o10100012043, 0o00100012043,
    0o20100013042, 0o10100013042, 0o30100003241], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o121000010210000220100001110, 0, 1, 4, 3, [0o40100001342, 0o50100021340, 0o50100031240,
    0o60100003241], [0, 1, 2, 3]⟩,
   ⟨4, 0o131000010210000320100001110, 0, 1, 4, 4, [0o70100003241, 0o100100031240, 0o101100021340,
    0o110100021340], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)])
    (imports :=
      [(5, 0o114100010132000110210004320200012120), (5, 0o114100010122000110210004220400012140),
       (5, 0o114100010132000110210004320300012130), (5, 0o112100010241000120410002440400011140),
       (5, 0o114100010232000120210004320200012120), (5, 0o212100020231000120310002330400011140),
       (5, 0o114100010132000110320004330300012230), (5, 0o114100010133000110220004320400013240),
       (5, 0o314100030241000120210004420400011140), (5, 0o214100020341000130410004440400011140)])
    (CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1852
