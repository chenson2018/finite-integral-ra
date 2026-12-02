/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part11

/-!
# The refutation of $2630_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨4, 0o331000030110000310100001110, 0, 1, 4, 2, [0o00400042130, 0o10100023140], [0, 1]⟩,
   ⟨4, 0o131000010310000330400001140, 0, 1, 2, 3, [0o20300004312, 0o01200003421, 0o01200002431,
    0o30000003214], [0, 1, 2, 3]⟩,
   ⟨4, 0o341000030410000440300001130, 0, 1, 1, 2, [0o40000032014, 0o50400043210, 0o50400042310,
    0o21300004302], [0, 1, 2, 3]⟩,
   ⟨4, 0o341000030110000410300001130, 0, 1, 1, 2, [0o60000032104, 0o70300004231, 0o100200003412,
    0o21300004302], [0, 1, 2, 3]⟩,
   ⟨4, 0o341000030410000440400001140, 0, 1, 2, 1, [0o110000032014, 0o121100031240], [0, 1]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (1, 0), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (0, 0)])
    (imports :=
      [(5, 0o323400030131000210310003330100041110), (5, 0o314100030341000130210004420400011140),
       (4, 0o131000010310000330300001130), (5, 0o114200010133000110330004330300023330),
       (5, 0o314100030141000110310004430200011120), (5, 0o312100030341000130410002440300011130),
       (5, 0o341100030111000410320001130100011210), (5, 0o111300010132000110310001330400032140),
       (5, 0o113100010143000110230003420100013310), (5, 0o314300030143000110420004440100033210),
       (5, 0o414300040434000140430004340200034320)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
